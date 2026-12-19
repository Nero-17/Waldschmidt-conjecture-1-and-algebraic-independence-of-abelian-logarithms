import Q484.Curve.SectionTwelveDivisorDenseN7

namespace Q484.Curve

/-- The class comparison and its evaluation on divisors remain geometric inputs. -/
theorem sectionTwelveDivisorQuotientN7 {X J : Type*} [AddCommGroup J]
    (a : X → J)
    (principal : Setoid {d : X →₀ ℤ // d.sum (fun _ n => n) = 0})
    (compareClass : Quotient principal ≃ J)
    (evaluate : ∀ d, compareClass (Quotient.mk principal d) =
      d.val.sum (fun x n => n • a x)) :
    ∀ z : J, ∃ d : X →₀ ℤ, d.sum (fun _ n => n) = 0 ∧
      d.sum (fun x n => n • a x) = z := by
  intro z
  obtain ⟨d, hd⟩ := Quotient.exists_rep (compareClass.symm z)
  exact ⟨d.val, d.property, (evaluate d).symm.trans
    ((congrArg compareClass hd).trans (compareClass.apply_symm_apply z))⟩

theorem sectionTwelveDivisorQuotientDenseN7 {X J : Type*} [AddCommGroup J]
    [TopologicalSpace J] (a : X → J) (o : X)
    (principal : Setoid {d : X →₀ ℤ // d.sum (fun _ n => n) = 0})
    (compareClass : Quotient principal ≃ J)
    (evaluate : ∀ d, compareClass (Quotient.mk principal d) =
      d.val.sum (fun x n => n • a x)) :
    Dense (AddSubgroup.closure (Set.range fun z : X × X => a z.1 - a z.2) : Set J) :=
  sectionTwelveDivisorDenseN7 a o
    (sectionTwelveDivisorQuotientN7 a principal compareClass evaluate)

#print axioms sectionTwelveDivisorQuotientN7
#print axioms sectionTwelveDivisorQuotientDenseN7
end Q484.Curve
