import Q484.CrystalFull.LiftGraph
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Filter MvPolynomial Topology
set_option maxHeartbeats 2000000

theorem entry75LocalRat (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (T : Bool × Bool → MvPolynomial Bool ℂ) (fc : AddMonoid.End W.toAffine.Point)
    (hf : represents W T fc) :
    ∀ᶠ P in cofinite, ∀ F : ℂ → W.toAffine.Point, F 0 = P →
      (∀ᶠ z in 𝓝 (0:ℂ), F z ≠ 0) →
      (∀ i, DifferentiableAt ℂ (fun z => affineCoords W.toAffine (F z) i) 0) →
      (∀ᶠ z in 𝓝 (0:ℂ), fc (F z) ≠ 0) ∧
      ∀ i, DifferentiableAt ℂ (fun z => affineCoords W.toAffine (fc (F z)) i) 0 := by
  let good := fun x => onGraph W.toAffine (fun j => T (false,j)) (fun j => T (true,j)) x (fc x)
  have h : ∀ᶠ P in cofinite, good P := hf
  filter_upwards [h] with P hp
  intro F he hn hd
  subst P
  have fin : Set.Finite {x | ¬ good x} := h
  have avoid : ∀ᶠ z in 𝓝 (0:ℂ), ∀ x ∈ {x | ¬ good x}, F z ≠ x := by
    apply (eventually_all_finite fin).mpr
    intro x hx
    by_cases h0 : x = 0
    · subst x
      exact hn
    have neq : affineCoords W.toAffine (F 0) ≠ affineCoords W.toAffine x := by
      intro e
      exact hx ((affineCoords_inj W.toAffine hp.1 h0 e) ▸ hp)
    have ct : ContinuousAt (fun z => affineCoords W.toAffine (F z)) 0 :=
      continuousAt_pi.mpr fun i => (hd i).continuousAt
    filter_upwards [ct.eventually_ne neq] with z hz
    exact fun eq => hz (congrArg (affineCoords W.toAffine) eq)
  have hg : ∀ᶠ z in 𝓝 (0:ℂ), good (F z) := by
    filter_upwards [avoid] with z hz
    by_contra bad
    exact hz (F z) bad rfl
  refine ⟨hg.mono (fun _ g => g.2.2.1),?_⟩
  intro i
  have poly (R : MvPolynomial Bool ℂ) :
      DifferentiableAt ℂ (fun z => eval (affineCoords W.toAffine (F z)) R) 0 := by
    induction R using MvPolynomial.induction_on with
    | C x => simp only [eval_C]; exact differentiableAt_const _
    | add R S hr hs => simp only [map_add]; exact hr.add hs
    | mul_X R b hr => simp only [map_mul,eval_X]; exact hr.mul (hd b)
  apply ((poly (T (false,i))).div (poly (T (true,i))) (hp.2.1 i)).congr_of_eventuallyEq
  filter_upwards [hg] with z hz
  exact hz.2.2.2 i

#print axioms entry75LocalRat
end Q484.JointCrystal
