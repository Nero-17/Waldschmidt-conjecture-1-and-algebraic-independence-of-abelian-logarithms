import Q484.HeightFull.MarkedOrbitIdentify
import Q484.SingleCrystal.ChainVectorModel
import Q484.Height.WeierstrassAction
namespace Q484.JointCrystal
open Q484.HeightFull WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [CharZero D]
    [Algebra K D] [Algebra D ℂ] [IsScalarTower K D ℂ]
    (M : ManyNodeVectorModel K) (g₂ g₃ : K)
local notation "W" => (markedShort g₂ g₃)
local notation "C₀" => (((W).baseChange K).baseChange ℂ).toAffine

theorem chainSelectEquiv [de : DecidableEq D] [(W).IsElliptic] [(C₀).IsElliptic]
    (image : Set.range M.e = ↑(vectorCubicSet (W).a₄ (W).a₆))
    (u : M.A.pointsOver ℂ ≃+ (C₀).Point)
    (rep : ∀ y : M.A.pointsOver ℂ, ∃ P : ellipticTriple C₀, tripleToAffine C₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i hi j) :
    ∃ b : M.A.pointsOver D ≃+ Point ((W).baseChange D),
      (letI := weierstrassAction W D
       ∀ (g : D ≃ₐ[K] D) z, b (g • z) = g • b z) ∧
      (∀ z x y h, b z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1]) := by
  have ed : de = (fun a b : D => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases ed
  obtain ⟨b,compat⟩ := markedOrbitIdentify (A:=M.A) (F:=D) M.e g₂ g₃ M.he image u rep
  refine ⟨b,?_,compat⟩
  letI := weierstrassAction W D
  intro g z
  by_cases hz : z = 0
  · subst z
    rw [smul_zero,map_zero,smul_zero]
  have hn := (map_ne_zero_iff b b.injective).mpr hz
  have hg : g • z ≠ 0 := by
    intro h
    apply hz
    simpa using congrArg (fun t : M.A.pointsOver D => g⁻¹ • t) h
  have hn' := (map_ne_zero_iff b b.injective).mpr hg
  cases hp : b z with
  | zero => exact (hn hp).elim
  | some x y h =>
    cases hq : b (g • z) with
    | zero => exact (hn' hq).elim
    | some x' y' h' =>
      obtain ⟨hm,hm'⟩ := compat z x y h hp
      obtain ⟨hs,hs'⟩ := compat (g • z) x' y' h' hq
      have co (j : Fin 3) : g (![x,y,1] j) = ![x',y',1] j := by
        rw [← hm',← hs']
        exact change_eval g.toAlgHom _ z.toMul hm hs
          (M.e.app (U K 2) (sectionEquiv K 2 (ratio K 2 j)))
      have ex : x' = g x := (co 0).symm
      have ey : y' = g y := (co 1).symm
      subst x' y'
      rfl
#print axioms chainSelectEquiv
end Q484.JointCrystal
