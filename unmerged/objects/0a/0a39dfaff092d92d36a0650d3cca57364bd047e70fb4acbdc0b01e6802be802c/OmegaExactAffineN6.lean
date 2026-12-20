import Q484.Unnumbered.OmegaExactChartN6
import Q484.Unnumbered.OmegaOrdinaryAnchorN6
import Q484.Unnumbered.OmegaNormalizedN6
namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

private theorem genericNonzeroValueN6 {K : Type} [Field K] (A : Over (Spec (.of K)))
    [IsIntegral A.left] (U : A.left.Opens) (hu : genericPoint A.left ∈ U)
    (s : Γ(A.left,U)) (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ U)
    (h : sectionValue U s x.left hx ≠ 0) :
    A.left.presheaf.germ U _ hu s ≠ 0 := by
  letI : Nonempty U := ⟨⟨_,hu⟩⟩
  intro he
  have hs : s = 0 := by
    apply A.left.germToFunctionField_injective U
    rw [map_zero]
    exact he
  apply h
  rw [hs]
  simp only [sectionValue,map_zero]

theorem omegaExactAffineN6 [DecidableEq Ω] (E : AbelianVariety ℚ)
    (c : CubicRepresentatives E) [IsIntegral (powerBaseObject E).variety.left] :
    let A := powerBaseObject E
    ∃ (U : A.variety.left.Opens) (_ : genericPoint A.variety.left ∈ U)
      (x y : Γ(A.variety.left,U)),
      ∀ (u : A.points) (hu : pointSupport A.variety u.toMul ∈ U),
        let a := sectionValue U x u.toMul.left hu
        let b := sectionValue U y u.toMul.left hu
        b ≠ 0 ∧ ∃ h : (descentCurve Ω).Nonsingular a b,
          c.coordinates.t Ω ((extendedPoints E).symm u) = .some a b h := by
  intro A
  obtain ⟨U,hu,s,ev⟩ := omegaExactChartN6 E c
  obtain ⟨u,hu',_⟩ := omegaOrdinaryAnchorN6 E c U ⟨_,hu⟩
  have hz := genericNonzeroValueN6 A.variety U hu (s 2) u.toMul hu' (ev u hu').1
  obtain ⟨V,hv,h,t,_,ht⟩ := omegaNormalizedN6 A.variety U hu s hz
  have val (v : A.points) (hv' : pointSupport A.variety v.toMul ∈ V) :
      ∃ hn : (descentCurve Ω).Nonsingular (sectionValue V (t 0) v.toMul.left hv')
          (sectionValue V (t 1) v.toMul.left hv'),
        c.coordinates.t Ω ((extendedPoints E).symm v) =
          .some (sectionValue V (t 0) v.toMul.left hv') (sectionValue V (t 1) v.toMul.left hv') hn := by
    rw [ht v.toMul hv' 0,ht v.toMul hv' 1]
    obtain ⟨hn,hp,he⟩ := ev v (h hv')
    rw [Point.toAffine_of_Z_ne_zero hp hn] at he
    exact ⟨_,he.symm⟩
  obtain ⟨w,hw,a,b,hp,hb,he⟩ := omegaOrdinaryAnchorN6 E c V ⟨_,hv⟩
  obtain ⟨_,hw'⟩ := val w hw
  have hne : sectionValue V (t 1) w.toMul.left hw ≠ 0 := by
    have eq := hw'.symm.trans he
    injection eq with _ h2
    exact h2.symm ▸ hb
  have hg := genericNonzeroValueN6 A.variety V hv (t 1) w.toMul hw hne
  obtain ⟨W,hwg,g,r,hr,hrv⟩ := omegaNormalizedN6 A.variety V hv (fun _ => t 1) hg
  refine ⟨W,hwg,A.variety.left.presheaf.map (homOfLE g).op (t 0),
    A.variety.left.presheaf.map (homOfLE g).op (t 1),?_⟩
  intro v hv'
  dsimp only
  rw [sectionValue_restrict A.variety v.toMul g (t 0) hv',
      sectionValue_restrict A.variety v.toMul g (t 1) hv']
  refine ⟨?_,val v (g hv')⟩
  intro hzero
  have hh := hrv v.toMul hv' 2
  rw [hr,hzero,zero_div] at hh
  simp only [sectionValue,map_one,one_ne_zero] at hh

#print axioms omegaExactAffineN6
end Q484.Unnumbered
