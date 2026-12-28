import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Push
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Faces of graph Lipschitz polytopes.

`N` is the neighbour list of a finite graph on `V`. The hypotheses `symm` and `loop` of the
theorems say that it is symmetric and has no loops. `body N o` is the set of all functions on `V`
that vanish at `o` and change by at most one along each edge. `Faces N o` is the type of its
nonempty convex extreme subsets. If the graph is connected, then `body N o` is a polytope of
dimension `|V| - 1` and these subsets are its nonempty faces. That last sentence is proved in the
paper and not here. -/

noncomputable section
open scoped Classical
open Finset
namespace Ternary
variable {V : Type} (N : V → Finset V) (o : V)

def body : Set (V → ℝ) :=
  {x | x o = 0 ∧ ∀ i j, j ∈ N i → |x i - x j| ≤ 1}

abbrev Faces :=
  {S : Set (V → ℝ) // IsExtreme ℝ (body N o) S ∧ Convex ℝ S ∧ S.Nonempty}

private def good (s : V → Fin 3) : Prop :=
  (∀ i, s i = 2 → ∃ j ∈ N i, s j = 0) ∧
  (∀ i, s i = 0 → ∃ j ∈ N i, s j = 2)

private def region (s : V → Fin 3) : Set (V → ℝ) :=
  {x ∈ body N o | ∀ i j, j ∈ N i → s i = 2 → s j = 0 → x i - x j = 1}

private def mark (v : Fin 3) : ℝ := if v = 0 then -1/2 else if v = 2 then 1/2 else 0

private def witness (s : V → Fin 3) (i : V) : ℝ := mark (s i) - mark (s o)

private theorem gap (i j : Fin 3) :
    |mark i - mark j| ≤ 1 ∧ (mark i - mark j = 1 ↔ i = 2 ∧ j = 0) := by
  fin_cases i <;> fin_cases j <;> norm_num [mark, abs_le]

private theorem gap' (s : V → Fin 3) (i j : V) :
    witness o s i - witness o s j = mark (s i) - mark (s j) := by
  unfold witness
  ring

private theorem mem_region (s : V → Fin 3) : witness o s ∈ region N o s := by
  refine ⟨⟨sub_self _,fun i j _ => ?_⟩,fun i j _ hi hj => ?_⟩
  · rw [gap']
    exact (gap _ _).1
  · rw [gap']
    exact (gap _ _).2.mpr ⟨hi,hj⟩

private theorem cv_region (s : V → Fin 3) : Convex ℝ (region N o s) := by
  intro x hx y hy a b ha hb hab
  simp only [region, body, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨⟨by rw [hx.1.1,hy.1.1];ring, fun i j h => ?_⟩, fun i j h hi hj => ?_⟩
  · obtain ⟨lx,ux⟩ := abs_le.mp (hx.1.2 i j h)
    obtain ⟨ly,uy⟩ := abs_le.mp (hy.1.2 i j h)
    apply abs_le.mpr
    constructor
    · nlinarith only [hab,mul_le_mul_of_nonneg_left lx ha,mul_le_mul_of_nonneg_left ly hb]
    · nlinarith only [hab,mul_le_mul_of_nonneg_left ux ha,mul_le_mul_of_nonneg_left uy hb]
  · nlinarith only [hab, congrArg (a * ·) (hx.2 i j h hi hj),
      congrArg (b * ·) (hy.2 i j h hi hj)]

private theorem extreme_region (s : V → Fin 3) : IsExtreme ℝ (body N o) (region N o s) := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  rintro x hx y hy z hz ⟨a,b,ha,hb,hab,rfl⟩
  refine ⟨hx, fun i j h hi hj => le_antisymm (abs_le.mp (hx.2 i j h)).2 ?_⟩
  have e := hz.2 i j h hi hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
  by_contra! l
  nlinarith only [hab,e,mul_lt_mul_of_pos_left l ha,
    mul_le_mul_of_nonneg_left (abs_le.mp (hy.2 i j h)).2 hb.le]

private theorem recovers (symm : ∀ i j, j ∈ N i → i ∈ N j)
    {s t : V → Fin 3} (hs : good N s) (ht : witness o t ∈ region N o s) (i : V) :
    (s i = 2 → t i = 2) ∧ (s i = 0 → t i = 0) := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := hs.1 i h
    have w := ht.2 i j hj h e
    rw [gap'] at w
    exact ((gap _ _).2.mp w).1
  · intro h
    obtain ⟨j,hj,e⟩ := hs.2 i h
    have w := ht.2 j i (symm i j hj) e h
    rw [gap'] at w
    exact ((gap _ _).2.mp w).2

variable [Fintype V]

private def words := univ.filter (good N)

private def encoding (symm : ∀ i j, j ∈ N i → i ∈ N j) :
    ↥(words N) ↪ Faces N o where
  toFun s := ⟨region N o s, extreme_region N o s, cv_region N o s, _, mem_region N o s⟩
  inj' := by
    rintro ⟨s,hs⟩ ⟨t,ht⟩ he
    have eq : region N o s = region N o t := congrArg Subtype.val he
    apply Subtype.ext
    funext i
    have a := recovers N o symm (mem_filter.mp hs).2
      (show witness o t ∈ region N o s by rw [eq]; exact mem_region N o t) i
    have b := recovers N o symm (mem_filter.mp ht).2
      (show witness o s ∈ region N o t by rw [← eq]; exact mem_region N o s) i
    change s i = t i
    omega

private def bad (i : V) (u v : Fin 3) : Finset (V → Fin 3) :=
  Fintype.piFinset fun j =>
    if j = i then {u} else if j ∈ N i then univ.erase v else univ

private theorem bad_size (loop : ∀ i, i ∉ N i) (i : V) (u v : Fin 3) :
    #(bad N i u v) = 2^(N i).card * 3^(Fintype.card V - 1 - (N i).card) := by
  rw [bad,Fintype.card_piFinset,
    ← mul_prod_erase _ _ (mem_univ i)]
  simp only [ite_true,card_singleton,one_mul]
  have e : ∀ j ∈ univ.erase i,
      #(if j = i then ({u} : Finset (Fin 3)) else if j ∈ N i then univ.erase v else univ) =
      if j ∈ N i then 2 else 3 := by
    intro j hj
    by_cases h : j ∈ N i <;>
      simp [h,(mem_erase.mp hj).1,card_erase_of_mem]
  rw [prod_congr rfl e,prod_ite (fun _ => 2) (fun _ => 3)]
  have sub : N i ⊆ univ.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨fun h => loop i (h ▸ hj),mem_univ j⟩
  rw [filter_mem_eq_inter,inter_eq_right.mpr sub,prod_const,prod_const]
  have eq : {j ∈ univ.erase i | j ∉ N i} = (univ.erase i) \ N i := by
    ext j; simp
  rw [eq,card_sdiff_of_subset sub,card_erase_of_mem (mem_univ i),card_univ]

private theorem size_bound (loop : ∀ i, i ∉ N i) :
    3 ^ Fintype.card V ≤ #(words N) +
      2 * ∑ i, 2^(N i).card * 3^(Fintype.card V - 1 - (N i).card) := by
  let S := univ.biUnion fun i => bad N i 2 0 ∪ bad N i 0 2
  have sub : (univ : Finset (V → Fin 3)) ⊆ words N ∪ S := by
    intro s _
    by_cases h : good N s
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ s,h⟩)
    apply mem_union_right
    rw [good] at h
    push Not at h
    have claim (u v : Fin 3) (i : V) (hi : s i = u) (hn : ∀ j ∈ N i, s j ≠ v) :
        s ∈ bad N i u v := by
      apply Fintype.mem_piFinset.mpr
      intro j
      by_cases a : j = i
      · simp [a,hi]
      · by_cases b : j ∈ N i
        · simp [a,b,hn j b]
        · simp [a,b]
    by_cases a : ∀ i, s i = 2 → ∃ j ∈ N i, s j = 0
    · obtain ⟨i,hi,hn⟩ := h a
      exact mem_biUnion.mpr ⟨i,mem_univ i,mem_union_right _ (claim 0 2 i hi hn)⟩
    · push Not at a
      obtain ⟨i,hi,hn⟩ := a
      exact mem_biUnion.mpr ⟨i,mem_univ i,mem_union_left _ (claim 2 0 i hi hn)⟩
  have e : #S ≤ 2 * ∑ i, 2^(N i).card * 3^(Fintype.card V - 1 - (N i).card) := by
    rw [mul_sum]
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    exact (card_union_le _ _).trans (by rw [bad_size N loop,bad_size N loop,two_mul])
  have t := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left e _))
  simpa [card_univ,Fintype.card_fun] using t

theorem dense_graph (symm : ∀ i j, j ∈ N i → i ∈ N j)
    (loop : ∀ i, i ∉ N i)
    (dense : (∑ i, 2^(N i).card * 3^(Fintype.card V - 1 - (N i).card)) ≤
      3^(Fintype.card V - 1)) :
    Nonempty (Fin (3 ^ (Fintype.card V - 1)) ↪ Faces N o) := by
  have h := size_bound N loop
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  have e : (3 : ℕ) ^ Fintype.card V = 3 ^ (Fintype.card V - 1) * 3 := by
    rw [← pow_succ,Nat.sub_add_cancel pos]
  rw [e] at h
  have c : Fintype.card (Fin (3 ^ (Fintype.card V - 1))) ≤ Fintype.card ↥(words N) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  exact ⟨f.trans (encoding N o symm)⟩

/-- The min-degree test. The assumption on k is the exact integer form of
k ≥ log base 3/2 of the number of vertices. -/
theorem dense_min_degree (symm : ∀ i j, j ∈ N i → i ∈ N j)
    (loop : ∀ i, i ∉ N i) (k : ℕ) (degree : ∀ i, k ≤ (N i).card)
    (enough : Fintype.card V * 2^k ≤ 3^k) :
    Nonempty (Fin (3 ^ (Fintype.card V - 1)) ↪ Faces N o) := by
  have upper (i : V) : (N i).card ≤ Fintype.card V - 1 := by
    have h : N i ⊆ univ.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun h => loop i (h ▸ hj),mem_univ j⟩
    simpa [card_erase_of_mem] using card_le_card h
  have lo := (degree o).trans (upper o)
  apply dense_graph N o symm loop
  calc
    _ ≤ ∑ _i : V, 2 ^ k * 3 ^ (Fintype.card V - 1 - k) := by
      refine sum_le_sum fun i _ => ?_
      have h1 := upper i
      have h2 := degree i
      calc
        _ = (2^k * 2^((N i).card - k)) * 3^(Fintype.card V - 1 - (N i).card) := by
          rw [← pow_add,Nat.add_sub_of_le h2]
        _ ≤ (2^k * 3^((N i).card - k)) * 3^(Fintype.card V - 1 - (N i).card) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))
        _ = _ := by rw [mul_assoc,← pow_add]; congr 2; omega
    _ = (Fintype.card V * 2^k) * 3^(Fintype.card V - 1 - k) := by
      rw [sum_const,card_univ,smul_eq_mul,← mul_assoc]
    _ ≤ 3 ^ k * 3 ^ (Fintype.card V - 1 - k) := Nat.mul_le_mul_right _ enough
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le lo]

end Ternary
