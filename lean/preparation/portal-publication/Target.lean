import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.Group.End

def wishpool_target_prop : Prop :=
  ∀ (G : Type*) [Group G], (Monoid.exponent G).Prime →
    ∀ (A : Type*) [CommGroup A] [Nontrivial A] (ρ : G →* MulAut A),
      (∀ g : G, g ≠ 1 → ∀ a : A, a ≠ 1 → ρ g a ≠ a) →
        IsCyclic G