import Q484.HeightFull.VectorProjectiveModel
import Q484.HeightFull.VectorPlaneCover
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Main
open Q484.Projection.ProjectiveChart Q484.Curve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K)

theorem vectorProjectiveRealization [DecidableEq ℂ] (W : WeierstrassCurve.Projective ℂ)
    [W.IsElliptic] (u : A.pointsOver ℂ ≃+ W.toAffine.Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ) (X Y : ℂ → ℂ)
    (aff : ∀ z ∉ L.lattice, ∃ h : W.toAffine.Nonsingular (X z) (Y z / 2),
      u (l z) = .some (X z) (Y z / 2) h) :
    (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 0 ∧
    (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2 ∧
    ∃ mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
      ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1] := by
  obtain ⟨P,hP,i,hi,hc⟩ := rep (l 0)
  rw [map_zero,map_zero] at hP
  change Point.toAffine W P.val = 0 at hP
  have hz : P.val 2 = 0 := by
    by_contra hn
    rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr P.property) hn] at hP
    contradiction
  have hn : P.val i ≠ 0 := by
    intro h
    apply P.property.1
    funext j
    rw [hc j,h,zero_mul]
    rfl
  have off (k : Fin 3) (hk : P.val k = 0) :
      (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K k := by
    intro hm
    exact mul_ne_zero hn ((affineCoord_ne (L := ℂ) (K := K) (I := Fin 3)
      ((l 0).toMul.left ≫ e) i hi k).mpr hm) ((hc k).symm.trans hk)
  refine ⟨off 0 (X_eq_zero_of_Z_eq_zero P.property.2 hz),off 2 hz,?_⟩
  have result (z : ℂ) (h : z ∉ L.lattice) :
      ∃ m : (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (l z) m = ![X z,Y z/2,1] := by
    obtain ⟨Q,hQ,j,hj,hd⟩ := rep (l z)
    obtain ⟨ha,he⟩ := aff z h
    have hp := hQ.trans he
    have hq : Q.val 2 ≠ 0 := by
      intro eq
      change Point.toAffine W Q.val = _ at hp
      rw [Point.toAffine_of_Z_eq_zero eq] at hp
      contradiction
    exact vectorProjectiveAffine (A := A) (F := ℂ) e (l z) W Q hq _ _ ha hp j hj hd
  exact ⟨fun z h => (result z h).choose,fun z h => (result z h).choose_spec⟩
#print axioms vectorProjectiveRealization
end Q484.HeightFull
