import Q484.Curve.SectionTwelveDivisorEvaluate23
import Q484.Curve.SectionTwelveDivisorQuotientN7

namespace Q484.Curve

theorem sectionTwelveDivisorJoin23 {X J : Type*} [AddCommGroup J] [TopologicalSpace J]
    (a : X → J) (o : X) (D : AddSubgroup (X →₀ ℤ))
    (degree : ∀ d, d ∈ D ↔ d.sum (fun _ n => n) = 0)
    (principal : AddSubgroup D) (e : (D ⧸ principal) ≃+ J)
    (delta : X → D)
    (points : ∀ x, (delta x).val = Finsupp.single x 1 - Finsupp.single o 1)
    (normalize : ∀ x, e (QuotientAddGroup.mk (delta x)) = a x - a o) :
    Dense (AddSubgroup.closure (Set.range fun z : X × X => a z.1 - a z.2) : Set J) := by
  classical
  let toD : {d : X →₀ ℤ // d.sum (fun _ n => n) = 0} → D :=
    fun d => ⟨d.val, (degree d.val).mpr d.property⟩
  let c := fun d => e (QuotientAddGroup.mk (toD d))
  have onto : Function.Surjective c := by
    intro z
    obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (e.symm z)
    exact ⟨⟨d.val, (degree d.val).mp d.property⟩,
      (congrArg e hd).trans (e.apply_symm_apply z)⟩
  let r := Setoid.ker c
  let f : Quotient r → J := Quotient.lift c (fun _ _ h => h)
  have bij : Function.Bijective f := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      exact fun _ _ h => Quotient.sound h
    · intro z
      obtain ⟨d, hd⟩ := onto z
      exact ⟨Quotient.mk r d, hd⟩
  apply sectionTwelveDivisorQuotientDenseN7 a o r (Equiv.ofBijective f bij)
  intro d
  exact (sectionTwelveDivisorEvaluate23 a o D degree principal e delta points normalize
    (toD d)).symm

#print axioms sectionTwelveDivisorJoin23
end Q484.Curve
