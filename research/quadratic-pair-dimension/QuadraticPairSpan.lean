import Mathlib

namespace QuadraticPairSpan

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

/-- Even alternating terms and the same terms ending in the first generator. -/
def terms (x y : Rˣ) : Set R :=
  Set.range (fun j : ℕ => ((x * y : Rˣ) : R) ^ j) ∪
    Set.range (fun j : ℕ => ((x * y : Rˣ) : R) ^ j * (x : R))

theorem adjoin_le_span (x y : Rˣ) (n : ℕ) (period : (x * y) ^ (n + 1) = 1)
    (a b c d : K)
    (xQuadratic : (x : R) * (x : R) = a • (x : R) + algebraMap K R b)
    (yQuadratic : (y : R) * (y : R) = c • (y : R) + algebraMap K R d) :
    (Algebra.adjoin K ({(x : R), (y : R)} : Set R)).toSubmodule ≤
      Submodule.span K (terms x y) := by
  let Z : R := (x * y : Rˣ)
  let S := Submodule.span K (terms x y)
  have term (j : ℕ) : Z ^ j ∈ S :=
    Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  have terminal (j : ℕ) : Z ^ j * (x : R) ∈ S :=
    Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have identity : (1 : R) ∈ S := by simpa using term 0
  have rightX (v : R) (hv : v ∈ S) : v * (x : R) ∈ S := by
    induction hv using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact terminal j
      · change Z ^ j * (x : R) * (x : R) ∈ S
        rw [mul_assoc, xQuadratic, mul_add, mul_smul_comm, ← Algebra.commutes b (Z ^ j),
          ← Algebra.smul_def]
        exact S.add_mem (S.smul_mem a (terminal j)) (S.smul_mem b (term j))
    | zero => simp
    | add u v hu hv ihU ihV => rw [add_mul]; exact S.add_mem ihU ihV
    | smul c w hw ih => rw [smul_mul_assoc]; exact S.smul_mem c ih
  have invPower : ((x * y)⁻¹ : Rˣ) = (x * y) ^ n := by
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ, period]
  have inverseY : ((y⁻¹ : Rˣ) : R) = Z ^ n * (x : R) := by
    have unitEq : y⁻¹ = (x * y)⁻¹ * x := by group
    rw [unitEq, invPower]
    rfl
  have reducedY : (y : R) = c • (1 : R) + d • ((y⁻¹ : Rˣ) : R) := by
    have extend := congrArg (· * ((y⁻¹ : Rˣ) : R)) yQuadratic
    simpa only [mul_assoc, Units.mul_inv, mul_one, add_mul, smul_mul_assoc,
      Algebra.smul_def] using extend
  have rightY (v : R) (hv : v ∈ S) : v * (y : R) ∈ S := by
    induction hv using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · change Z ^ j * (y : R) ∈ S
        rw [reducedY, inverseY, mul_add, mul_smul_comm, mul_smul_comm,
          mul_one, ← mul_assoc, ← pow_add]
        exact S.add_mem (S.smul_mem c (term j)) (S.smul_mem d (terminal (j + n)))
      · change Z ^ j * (x : R) * (y : R) ∈ S
        rw [mul_assoc, ← Units.val_mul, ← pow_succ]
        exact term (j + 1)
    | zero => simp
    | add u v hu hv ihU ihV => rw [add_mul]; exact S.add_mem ihU ihV
    | smul c w hw ih => rw [smul_mul_assoc]; exact S.smul_mem c ih
  have rightPower (u : R) (hu : u ∈ S) (j : ℕ) : u * Z ^ j ∈ S := by
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      change u * Z ^ j * ((x : R) * (y : R)) ∈ S
      rw [← mul_assoc]
      exact rightY _ (rightX _ ih)
  let B : Subalgebra K R :=
    { carrier := S
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      one_mem' := identity
      algebraMap_mem' := fun t => by simpa [Algebra.smul_def] using S.smul_mem t identity
      mul_mem' := fun {u v} hu hv => by
        change u * v ∈ S
        induction hv using Submodule.span_induction with
        | mem w hw =>
          rcases hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact rightPower u hu j
          · change u * (Z ^ j * (x : R)) ∈ S
            rw [← mul_assoc]
            exact rightX _ (rightPower u hu j)
        | zero => simp
        | add s t hs ht ihS ihT => rw [mul_add]; exact S.add_mem ihS ihT
        | smul t w hw ih => rw [mul_smul_comm]; exact S.smul_mem t ih }
  have containment : Algebra.adjoin K ({(x : R), (y : R)} : Set R) ≤ B := by
    apply Algebra.adjoin_le
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · change (x : R) ∈ S
      simpa using rightX 1 identity
    · change (y : R) ∈ S
      simpa using rightY 1 identity
  exact containment

theorem finite_adjoin_and_finrank_le (x y : Rˣ) (n : ℕ) (period : (x * y) ^ (n + 1) = 1)
    (a b c d : K)
    (xQuadratic : (x : R) * (x : R) = a • (x : R) + algebraMap K R b)
    (yQuadratic : (y : R) * (y : R) = c • (y : R) + algebraMap K R d) :
    Module.Finite K (Algebra.adjoin K ({(x : R), (y : R)} : Set R)) ∧
    Module.finrank K (Algebra.adjoin K ({(x : R), (y : R)} : Set R)) ≤ 2 * (n + 1) := by
  let Z : R := (x * y : Rˣ)
  let vectors : Fin (n + 1) ⊕ Fin (n + 1) → R :=
    Sum.elim (fun j => Z ^ j.val) (fun j => Z ^ j.val * (x : R))
  have periodInRing : Z ^ (n + 1) = 1 := by
    exact congrArg (fun z : Rˣ => (z : R)) period
  have reduction (j : ℕ) : Z ^ j = Z ^ (j % (n + 1)) := by
    calc
      Z ^ j = Z ^ (j % (n + 1) + (n + 1) * (j / (n + 1))) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, periodInRing, one_pow, mul_one]
  have covered : terms x y ⊆ Set.range vectors := by
    intro w hw
    rcases hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨Sum.inl ⟨j % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, (reduction j).symm⟩
    · exact ⟨Sum.inr ⟨j % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
        congrArg (· * (x : R)) (reduction j).symm⟩
  have contained : (Algebra.adjoin K ({(x : R), (y : R)} : Set R)).toSubmodule ≤
      Submodule.span K (Set.range vectors) :=
    (adjoin_le_span x y n period a b c d xQuadratic yQuadratic).trans (Submodule.span_mono covered)
  let : Module.Finite K (Submodule.span K (Set.range vectors)) :=
    Module.Finite.span_of_finite K (Set.finite_range vectors)
  refine ⟨Module.Finite.of_injective (Submodule.inclusion contained) (Submodule.inclusion_injective _), ?_⟩
  exact (Submodule.finrank_mono contained).trans (by
    simpa only [Set.finrank, Fintype.card_sum, Fintype.card_fin, two_mul] using
      (finrank_range_le_card (R := K) vectors))


theorem finite_adjoin_and_finrank_le_of_norm_zero (x y : Rˣ) (n : ℕ)
    (period : (x * y) ^ (n + 2) = 1)
    (normZero : ∑ j ∈ Finset.range (n + 2), ((x * y : Rˣ) : R) ^ j = 0)
    (a b c d : K)
    (xQuadratic : (x : R) * (x : R) = a • (x : R) + algebraMap K R b)
    (yQuadratic : (y : R) * (y : R) = c • (y : R) + algebraMap K R d) :
    Module.Finite K (Algebra.adjoin K ({(x : R), (y : R)} : Set R)) ∧
    Module.finrank K (Algebra.adjoin K ({(x : R), (y : R)} : Set R)) ≤ 2 * (n + 1) := by
  let Z : R := (x * y : Rˣ)
  let vectors : Fin (n + 1) ⊕ Fin (n + 1) → R :=
    Sum.elim (fun j => Z ^ j.val) (fun j => Z ^ j.val * (x : R))
  let S := Submodule.span K (Set.range vectors)
  have lowerTerm (j : ℕ) (hj : j < n + 1) : Z ^ j ∈ S :=
    Submodule.subset_span ⟨Sum.inl ⟨j, hj⟩, rfl⟩
  have lowerTerminal (j : ℕ) (hj : j < n + 1) : Z ^ j * (x : R) ∈ S :=
    Submodule.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩
  have lastPower : Z ^ (n + 1) = -(∑ j ∈ Finset.range (n + 1), Z ^ j) := by
    change ∑ j ∈ Finset.range (n + 2), Z ^ j = 0 at normZero
    rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ] at normZero
    exact eq_neg_of_add_eq_zero_right normZero
  have periodInRing : Z ^ (n + 2) = 1 :=
    congrArg (fun z : Rˣ => (z : R)) period
  have reduction (j : ℕ) : Z ^ j = Z ^ (j % (n + 2)) := by
    calc
      Z ^ j = Z ^ (j % (n + 2) + (n + 2) * (j / (n + 2))) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, periodInRing, one_pow, mul_one]
  have covered : terms x y ⊆ S := by
    rintro v (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · change Z ^ j ∈ S
      rw [reduction]
      by_cases bound : j % (n + 2) < n + 1
      · exact lowerTerm _ bound
      · have last : j % (n + 2) = n + 1 := by
          have := Nat.mod_lt j (by omega : 0 < n + 2)
          omega
        rw [last, lastPower]
        exact S.neg_mem (S.sum_mem fun i hi => lowerTerm i (Finset.mem_range.mp hi))
    · change Z ^ j * (x : R) ∈ S
      rw [reduction]
      by_cases bound : j % (n + 2) < n + 1
      · exact lowerTerminal _ bound
      · have last : j % (n + 2) = n + 1 := by
          have := Nat.mod_lt j (by omega : 0 < n + 2)
          omega
        rw [last, lastPower, neg_mul, Finset.sum_mul]
        exact S.neg_mem (S.sum_mem fun i hi => lowerTerminal i (Finset.mem_range.mp hi))
  have containsAdjoin : (Algebra.adjoin K ({(x : R), (y : R)} : Set R)).toSubmodule ≤ S :=
    (adjoin_le_span x y (n + 1) period a b c d xQuadratic yQuadratic).trans
      (Submodule.span_le.mpr covered)
  let : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range vectors)
  refine ⟨Module.Finite.of_injective (Submodule.inclusion containsAdjoin)
    (Submodule.inclusion_injective _), ?_⟩
  exact (Submodule.finrank_mono containsAdjoin).trans (by
    simpa only [Set.finrank, Fintype.card_sum, Fintype.card_fin, two_mul] using
      (finrank_range_le_card (R := K) vectors))

end QuadraticPairSpan

#print axioms QuadraticPairSpan.adjoin_le_span

#print axioms QuadraticPairSpan.finite_adjoin_and_finrank_le

#print axioms QuadraticPairSpan.finite_adjoin_and_finrank_le_of_norm_zero
