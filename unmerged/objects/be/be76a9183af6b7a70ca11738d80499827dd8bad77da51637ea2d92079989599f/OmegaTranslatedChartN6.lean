import Q484.Unnumbered.ChordOnOpenN6
import Q484.Unnumbered.ChordOnPointsN6
import Q484.Unnumbered.OmegaCommonOpenN6
namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
set_option maxHeartbeats 2400000
local notation "Ω" => AlgebraicClosure ℚ
theorem omegaTranslatedChartN6 [DecidableEq Ω] (E : AbelianVariety ℚ)
    (c : CubicRepresentatives E) [IsIntegral (powerBaseObject E).variety.left] :
    let A := powerBaseObject E
    ∃ (U : A.variety.left.Opens) (_ : genericPoint A.variety.left ∈ U)
      (s : Fin 3 → Γ(A.variety.left,U)) (b : (descentCurve Ω).Point),
      ∀ (u : A.points) (hu : pointSupport A.variety u.toMul ∈ U),
        let p := fun i => sectionValue U (s i) u.toMul.left hu
        p 2 ≠ 0 ∧ (descentProjective Ω).Nonsingular p ∧
          Point.toAffine (descentProjective Ω) p =
            c.coordinates.t Ω ((extendedPoints E).symm u) + b := by
  intro A
  obtain ⟨ch, alg, y, hf, _, _, U, hu, _, s, hs, _, hi, ev⟩ := omegaCommonOpenN6 E c
  let D := {u : A.points | pointSupport A.variety u.toMul ∈ U}
  let p := fun u : A.points => if h : pointSupport A.variety u.toMul ∈ U then
    (fun i => sectionValue U (s i) u.toMul.left h) else (0 : Fin 3 → Ω)
  have hp (u : A.points) (h : u ∈ D) :
      p u = fun i => sectionValue U (s i) u.toMul.left h := dif_pos h
  have hx (u : A.points) (h : u ∈ D) : p u 2 ≠ 0 ∧ (descentProjective Ω).Nonsingular (p u) := by
    rw [hp u h]
    exact ev u.toMul h
  have hc (u : A.points) (a : u ∈ D) (v : A.points) (b : v ∈ D) (ne : v-u ≠ 0) :
      chordCleared (c.rep Ω ((extendedPoints E).symm (v-u))).val (p u) (p v) := by
    rw [hp u a,hp v b]
    exact chordOnOpenN6 E c y hf U s hu hs u v a b ne
  obtain ⟨b,hb⟩ := chord_on_pointsN6 E c D hi p (fun u h => (hx u h).2)
    (fun u h => (hx u h).1) hc
  refine ⟨U,hu,s,b,fun u h => ⟨(ev u.toMul h).1,(ev u.toMul h).2,?_⟩⟩
  have e := hb u h
  rw [hp u h] at e
  exact e

#print axioms omegaTranslatedChartN6
end
end Q484.Unnumbered
