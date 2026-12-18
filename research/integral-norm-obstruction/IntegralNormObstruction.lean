import Mathlib

open scoped MonoidAlgebra

namespace IntegralNormObstruction

variable {G : Type*} [Group G]

noncomputable def norm (R : Type*) [Ring R] (p : ℕ) (g : G) : MonoidAlgebra R G :=
  ∑ i ∈ Finset.range p, MonoidAlgebra.single (g ^ i) 1

noncomputable def normIdeal (R : Type*) [Ring R] (p : ℕ) : TwoSidedIdeal (MonoidAlgebra R G) :=
  TwoSidedIdeal.span {x | ∃ g : G, g ≠ 1 ∧ x = norm R p g}

theorem normIdeal_le_comap {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (p : ℕ) :
    normIdeal R p ≤ (normIdeal (G := G) S p).comap (MonoidAlgebra.mapRingHom G f) := by
  apply TwoSidedIdeal.span_le.mpr
  rintro _ ⟨g, hg, rfl⟩
  change norm R p g ∈ (normIdeal (G := G) S p).comap (MonoidAlgebra.mapRingHom G f)
  rw [TwoSidedIdeal.mem_comap]
  have hmap : MonoidAlgebra.mapRingHom G f (norm R p g) = norm S p g := by
    simp [norm, map_sum, MonoidAlgebra.mapRingHom_single]
  rw [hmap]
  exact TwoSidedIdeal.subset_span ⟨g, hg, rfl⟩

/-- An integral norm relation for a scalar obstructs every field in which that scalar is nonzero. -/
theorem one_mem_normIdeal_of_intCast {K : Type*} [Field K] (p : ℕ) (d : ℤ)
    (certificate : (d : MonoidAlgebra ℤ G) ∈ normIdeal ℤ p) (nonzero : (d : K) ≠ 0) :
    (1 : MonoidAlgebra K G) ∈ normIdeal K p := by
  have mapped := normIdeal_le_comap (G := G) (Int.castRingHom K) p certificate
  rw [TwoSidedIdeal.mem_comap, map_intCast] at mapped
  let e : K →+* MonoidAlgebra K G := algebraMap K _
  have cast_cert : e (d : K) ∈ normIdeal K p := by
    simpa only [e, map_intCast] using mapped
  have product := (normIdeal (G := G) K p).mul_mem_left (e ((d : K)⁻¹)) _ cast_cert
  rwa [← map_mul, inv_mul_cancel₀ nonzero, map_one] at product


private noncomputable def rationalize : MonoidAlgebra ℤ G →+* MonoidAlgebra ℚ G :=
  MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ)

private theorem clear_denominators (x : MonoidAlgebra ℚ G) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ y : MonoidAlgebra ℤ G, d • x = rationalize y := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    exact ⟨1, one_ne_zero, MonoidAlgebra.of ℤ G g, by
      simp [rationalize, MonoidAlgebra.of_apply]⟩
  | add x y hx hy =>
    obtain ⟨d, hd, a, ha⟩ := hx
    obtain ⟨e, he, b, hb⟩ := hy
    refine ⟨d * e, mul_ne_zero hd he, e • a + d • b, ?_⟩
    rw [zsmul_add, map_add, map_zsmul, map_zsmul, ← ha, ← hb, smul_smul, smul_smul, mul_comm e d]
  | smul q x hx =>
    obtain ⟨d, hd, a, ha⟩ := hx
    refine ⟨(q.den : ℤ) * d, mul_ne_zero (by exact_mod_cast q.den_ne_zero) hd,
        q.num • a, ?_⟩
    rw [mul_zsmul, map_zsmul, ← ha]
    simp only [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul]
    congr 1
    calc
      _ = (d : ℚ) * ((q.den : ℚ) * q) := by ring
      _ = _ := by rw [Rat.den_mul_eq_num, mul_comm]

/-- Rational collapse of the norm quotient has an integral certificate. -/
theorem exists_integral_certificate (p : ℕ)
    (collapse : (1 : MonoidAlgebra ℚ G) ∈ normIdeal ℚ p) :
    ∃ d : ℤ, d ≠ 0 ∧ (d : MonoidAlgebra ℤ G) ∈ normIdeal ℤ p := by
  classical
  let predicate (x : MonoidAlgebra ℚ G) :=
    ∃ d : ℤ, d ≠ 0 ∧ ∃ y : MonoidAlgebra ℤ G, y ∈ normIdeal ℤ p ∧
      d • x = rationalize y
  have clear (x : MonoidAlgebra ℚ G) (hx : x ∈ normIdeal ℚ p) : predicate x := by
    induction hx using TwoSidedIdeal.span_induction with
    | mem x hx =>
      rcases hx with ⟨g, hg, rfl⟩
      refine ⟨1, one_ne_zero, norm ℤ p g, TwoSidedIdeal.subset_span ⟨g, hg, rfl⟩, ?_⟩
      simp [rationalize, norm, map_sum]
    | zero =>
      exact ⟨1, one_ne_zero, 0, TwoSidedIdeal.zero_mem _, by simp⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨d, hd, a, ha, hx⟩ := ihx
      obtain ⟨e, he, b, hb, hy⟩ := ihy
      refine ⟨d * e, mul_ne_zero hd he, (e : MonoidAlgebra ℤ G) * a + (d : MonoidAlgebra ℤ G) * b,
        TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_left _ _ _ ha)
          (TwoSidedIdeal.mul_mem_left _ _ _ hb), ?_⟩
      rw [zsmul_add, map_add, map_mul, map_mul, map_intCast, map_intCast, ← hx, ← hy,
        ← zsmul_eq_mul, ← zsmul_eq_mul, smul_smul, smul_smul, mul_comm e d]
    | neg x hx ih =>
      obtain ⟨d, hd, a, ha, hx⟩ := ih
      exact ⟨d, hd, -a, TwoSidedIdeal.neg_mem _ ha, by rw [smul_neg, hx, map_neg]⟩
    | left_absorb r x hx ih =>
      obtain ⟨d, hd, a, ha, hx⟩ := ih
      obtain ⟨e, he, b, hr⟩ := clear_denominators r
      refine ⟨d * e, mul_ne_zero hd he, b * a, TwoSidedIdeal.mul_mem_left _ _ _ ha, ?_⟩
      rw [map_mul, ← hr, ← hx, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
    | right_absorb r x hx ih =>
      obtain ⟨d, hd, a, ha, hx⟩ := ih
      obtain ⟨e, he, b, hr⟩ := clear_denominators r
      refine ⟨d * e, mul_ne_zero hd he, a * b, TwoSidedIdeal.mul_mem_right _ _ _ ha, ?_⟩
      rw [map_mul, ← hx, ← hr, smul_mul_assoc, mul_smul_comm, smul_smul]
  obtain ⟨d, hd, a, ha, h⟩ := clear 1 collapse
  refine ⟨d, hd, ?_⟩
  have inclusion : Function.Injective (rationalize (G := G)) := by
    intro x y h
    ext g
    apply Int.cast_injective (α := ℚ)
    simpa [rationalize] using congrArg (fun z : MonoidAlgebra ℚ G => z.coeff g) h
  have same : (d : MonoidAlgebra ℤ G) = a := by
    apply inclusion
    simpa [map_intCast, zsmul_eq_mul] using h
  exact same ▸ ha

/-- Rational collapse excludes all positive characteristics except possible divisors
of a single nonzero integer. -/
theorem obstruction_across_characteristics (p : ℕ)
    (collapse : (1 : MonoidAlgebra ℚ G) ∈ normIdeal ℚ p) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (K : Type*) [Field K] (q : ℕ) [CharP K q],
      ¬ (q : ℤ) ∣ d → (1 : MonoidAlgebra K G) ∈ normIdeal K p := by
  obtain ⟨d, hd, certificate⟩ := exists_integral_certificate p collapse
  refine ⟨d, hd, ?_⟩
  intro K field q characteristic notDivides
  exact one_mem_normIdeal_of_intCast p d certificate
    (fun zero => notDivides ((CharP.intCast_eq_zero_iff K q d).mp zero))

end IntegralNormObstruction

#print axioms IntegralNormObstruction.one_mem_normIdeal_of_intCast
#print axioms IntegralNormObstruction.exists_integral_certificate
#print axioms IntegralNormObstruction.obstruction_across_characteristics
