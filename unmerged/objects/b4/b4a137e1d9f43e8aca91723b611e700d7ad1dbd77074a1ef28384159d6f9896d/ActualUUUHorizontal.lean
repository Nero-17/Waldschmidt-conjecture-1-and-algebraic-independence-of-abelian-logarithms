import Q484.HeightFull.ActualUUURead
import Q484.HeightFull.ActualUUUOpen
import Q484.HeightFull.ActualAffineCoordinatePivot
import Q484.HeightFull.ActualBostPointValue
import Q484.HeightFull.ActionPolarParam
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open CategoryTheory.Limits CartesianMonoidalCategory
theorem actualUUUHorizontalSome {g₂ g₃ x y X Y : ℂ}
    [(markedShort g₂ g₃).IsElliptic]
    (p : (markedShort g₂ g₃).Nonsingular x y)
    (q : (markedShort g₂ g₃).Nonsingular X Y)
    (hs : WeierstrassCurve.Affine.Point.some x y p + WeierstrassCurve.Affine.Point.some X Y q ≠ 0)
    (hd : WeierstrassCurve.Affine.Point.some x y p - WeierstrassCurve.Affine.Point.some X Y q ≠ 0) :
    x ≠ X := by
  intro e
  subst X
  have h := (actualUUUPoint p q hs).resolve_left (not_not.mpr (sub_self x))
  have hp := (WeierstrassCurve.Affine.equation_iff _ _).mp p.1
  have hq := (WeierstrassCurve.Affine.equation_iff _ _).mp q.1
  simp only [markedShort] at hp hq
  have he : (Y-y)*(Y+y) = 0 := by linear_combination hq - hp
  have ey := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h)
  subst Y
  exact hd (sub_self _)

theorem actualUUUHorizontal {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (P Q : C.pointsOver ℂ)
    (hP : P.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (hQ : Q.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (hPlus : (P+Q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (hMinus : (P-Q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2) :
    markedX (u P) ≠ markedX (u Q) := by
  have read (R : C.pointsOver ℂ) (hr : R.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2) :
      ∃ x y h, u R = WeierstrassCurve.Affine.Point.some x y h := by
    obtain ⟨x,y,h,eq,_⟩ := actualUUURead e u rep (𝟙 _) (vectorOpenPoint C _ R hr).left R
      (by rw [Category.id_comp]; exact congrArg CommaMorphism.left (vectorOpenPoint_fac C _ R hr))
    exact ⟨x,y,h,eq⟩
  have nz (R : C.pointsOver ℂ) (hr : R.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2) :
      u R ≠ 0 := by
    obtain ⟨x,y,h,eq⟩ := read R hr
    rw [eq]
    intro h₀
    cases h₀
  obtain ⟨x,y,p,hp⟩ := read P hP
  obtain ⟨X,Y,q,hq⟩ := read Q hQ
  have hs := nz _ hPlus
  have hd := nz _ hMinus
  rw [map_add,hp,hq] at hs
  rw [map_sub,hp,hq] at hd
  rw [hp,hq]
  exact actualUUUHorizontalSome p q hs hd

#print axioms actualUUUHorizontal
end Q484.HeightFull
