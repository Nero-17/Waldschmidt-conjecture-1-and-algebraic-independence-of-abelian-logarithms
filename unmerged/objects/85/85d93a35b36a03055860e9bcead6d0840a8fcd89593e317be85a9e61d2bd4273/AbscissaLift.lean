import Q484.HeightFull.AbscissaPoint
import Q484.HeightFull.AbscissaShort
import Q484.HeightFull.AbscissaQuadratic
import Q484.HeightFull.AbscissaSingle

namespace Q484.HeightFull
open Q484.Height Q484.AddChange
open scoped Classical
variable {F Ω : Type} [Field F] [Field Ω] [DecidableEq F] [DecidableEq Ω]
  {W : WeierstrassCurve.Affine F} {E : WeierstrassCurve.Affine Ω}

noncomputable def abscissaLift (f : F →+* Ω) (eq : (W.map f).toAffine = E) :
    W.Point →+ E.Point := by
  subst E
  exact abscissaPoint W f

theorem abscissaLift_X (f : F →+* Ω) (eq : (W.map f).toAffine = E) (P : W.Point) :
    f (markedX P) = markedX (abscissaLift f eq P) := by
  subst E
  rw [markedX_eq_affineCoords,markedX_eq_affineCoords]
  exact (abscissaPoint_coords W f P).symm

theorem abscissaLift_three (f : F →+* Ω) (eq : (W.map f).toAffine = E)
    (P D : W.Point) (Y T : E.Point) (hy : abscissaLift f eq P = Y)
    (ht : abscissaLift f eq D = T) :
    f (markedX P) = markedX Y ∧ f (markedX (P+D)) = markedX (Y+T) ∧
    f (markedX (P-D)) = markedX (Y-T) := by
  rw [abscissaLift_X f eq,abscissaLift_X f eq,abscissaLift_X f eq,map_add,map_sub,hy,ht]
  exact ⟨rfl,rfl,rfl⟩

theorem abscissaComparison (E : WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (K : Type) [Field K] [NumberField K] (f : K →+* Ω) (x : K),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : E.Point → ℝ) (C : ℝ)
    (para : ∀ P Q, H (P+Q) + H (P-Q) = 2*H P + 2*H Q)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ C) :
    (∀ P, 0 ≤ H P) ∧ (∀ (n : ℕ) P, H (n • P) = (n : ℝ)^2 * H P) ∧ 0 ≤ C ∧
    ∀ (K : Type) [Field K] [NumberField K] (f : K →+* Ω) (P : E.Point) (x : K),
      f x = markedX P → affineHeight (fun _ : Unit => x) ≤ 2 * H P + C := by
  have scale := abscissaScale H para
  refine ⟨abscissaNonneg H scale (B := -C/2) ?_,scale,(abs_nonneg _).trans (diff 0),?_⟩
  · intro P
    linarith only [hh (markedX P), (le_abs_self _).trans (diff P)]
  · intro K _ _ f P x hx
    rw [← norm K f x,hx]
    linarith only [(le_abs_self _).trans (diff P)]

#print axioms abscissaLift_three
#print axioms abscissaComparison
end Q484.HeightFull
