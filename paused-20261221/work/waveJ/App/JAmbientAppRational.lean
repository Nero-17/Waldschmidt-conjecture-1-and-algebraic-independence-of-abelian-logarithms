import JRealAppRestriction

namespace Q484.Perimeter.Scalar
open scoped Classical
noncomputable section

def OrdinarySystem.restrictRat1454 {S : Type} [Fintype S] (P : OrdinarySystem ℂ S) :
    OrdinarySystem ℚ S where
  value d _ V := P.value d (fun x => (V x : ℂ))
  unit c hc := P.unit (c : ℂ) (by exact_mod_cast hc)
  mono d e _ _ M V := by
    let A : ∀ i, Matrix (d i) (e i) ℂ := fun i x y => (M i x y : ℂ)
    have eqn : (fun x => (contractSites (𝕜 := ℚ) M V x : ℂ)) =
        contractSites A (fun x => (V x : ℂ)) := by
      funext x
      simp only [contractSites, A, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
    rw [eqn]
    exact P.mono d e A _
  mult J _ _ d _ V := by
    have eqn : (fun x => (siteProduct (𝕜 := ℚ) V x : ℂ)) =
        siteProduct (𝕜 := ℂ) (d := d) (fun j x => (V j x : ℂ)) := by
      funext x
      simp only [siteProduct, Rat.cast_prod]
    rw [eqn]
    exact P.mult J d (fun j x => (V j x : ℂ))

def WholePlane.restrictRat1454 {Δ : Set (ℝ × ℝ) → ℝ} (G : WholePlane ℂ Δ) :
    WholePlane ℚ Δ where
  atSites S _ p hp ap := (G.atSites S p hp ap).restrictRat1454

theorem representRestriction1454 {Δ : Set (ℝ × ℝ) → ℝ}
    (R : Raw ℂ Δ) (G : WholePlane ℂ Δ) (rep : R.represents G) :
    R.restrictScalars1444.represents G.restrictRat1454 := by
  intro S inst p hp ap D fin V hn
  have hn' : (fun x => (V x : ℂ)) ≠ 0 := by
    intro hz
    apply hn
    funext x
    have hx : (V x : ℂ) = 0 := congrFun hz x
    exact_mod_cast hx
  exact rep S p hp ap D (fun x => (V x : ℂ)) hn'

end
end Q484.Perimeter.Scalar
