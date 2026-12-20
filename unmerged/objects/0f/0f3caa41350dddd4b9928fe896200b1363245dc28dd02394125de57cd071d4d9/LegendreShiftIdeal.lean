import Mathlib
namespace Q484.Crystal
noncomputable section
open MvPolynomial
set_option maxHeartbeats 2200000
local notation "Idx" => Fin 2 × Fin 2
variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

def legendreShearAdj (r f : A) (x : Idx → A) : Idx → A := fun ij =>
  (!![x (1,1) - x (0,1)*f, -x (0,1);
    x (0,0)*f-x (1,0)+r*(x (1,1)-x (0,1)*f), x (0,0)-r*x (0,1)] :
    Matrix (Fin 2) (Fin 2) A) ij.1 ij.2

theorem legendreShearAdj_inverse (r f : A) (x : Idx → A) :
    legendreShearAdj f r (legendreShearAdj r f x) = x := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [legendreShearAdj] <;> ring

def legendreShiftSubst (r f : K) : MvPolynomial Idx K →ₐ[K] MvPolynomial Idx K :=
  aeval (legendreShearAdj (C r) (C f) X)

theorem legendreShiftSubst_eval (r f : K) (x : Idx → A) (p : MvPolynomial Idx K) :
    aeval x (legendreShiftSubst r f p) =
      aeval (legendreShearAdj (algebraMap K A r) (algebraMap K A f) x) p := by
  suffices (aeval x).comp (legendreShiftSubst r f) =
      aeval (legendreShearAdj (algebraMap K A r) (algebraMap K A f) x) from
    DFunLike.congr_fun this p
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [legendreShiftSubst,legendreShearAdj]

theorem legendreShiftSubst_inverse (r f : K) (p : MvPolynomial Idx K) :
    legendreShiftSubst f r (legendreShiftSubst r f p) = p := by
  change aeval (legendreShearAdj (C f) (C r) X) (legendreShiftSubst r f p) = p
  rw [legendreShiftSubst_eval r f (legendreShearAdj (C f) (C r) X)]
  change aeval (legendreShearAdj (C r) (C f) (legendreShearAdj (C f) (C r) X)) p = p
  rw [legendreShearAdj_inverse]
  simp

def legendreSLRelation (K : Type*) [CommRing K] : MvPolynomial Idx K :=
  X (0,0)*X (1,1)-X (0,1)*X (1,0)-1

theorem legendreShiftSubst_relation (r f : K) :
    legendreShiftSubst r f (legendreSLRelation K) = legendreSLRelation K := by
  simp [legendreSLRelation,legendreShiftSubst,legendreShearAdj]
  ring

theorem legendreShiftSubst_dvd (r f : K) (p : MvPolynomial Idx K) :
    legendreSLRelation K ∣ legendreShiftSubst r f p ↔ legendreSLRelation K ∣ p := by
  constructor
  · intro h
    simpa only [legendreShiftSubst_relation,legendreShiftSubst_inverse] using
      map_dvd (legendreShiftSubst f r) h
  · intro h
    simpa only [legendreShiftSubst_relation] using map_dvd (legendreShiftSubst r f) h

theorem legendreShiftIdeal (r f : K) (x : Idx → A) :
    (∀ p : MvPolynomial Idx K,
      aeval (legendreShearAdj (algebraMap K A r) (algebraMap K A f) x) p = 0 ↔
        legendreSLRelation K ∣ p) ↔
    (∀ p : MvPolynomial Idx K, aeval x p = 0 ↔ legendreSLRelation K ∣ p) := by
  constructor
  · intro h p
    simpa only [legendreShiftSubst_eval,legendreShearAdj_inverse,legendreShiftSubst_dvd]
      using h (legendreShiftSubst f r p)
  · intro h p
    rw [← legendreShiftSubst_eval,h,legendreShiftSubst_dvd]
#print axioms legendreShiftIdeal
end
end Q484.Crystal

