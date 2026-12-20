import Q484.HeightFull.ChosenDirectGrid

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Mixed NumberField IsDedekindDomain
open scoped NumberField

/-- The additive structure for row shifts. The character group uses the
ordinary multiplicative structure of the same type synonym. -/
scoped instance psiRowAdd {d N : ℕ} : AddCommGroup (Multiplicative (Fin d → ZMod N)) :=
  inferInstanceAs (AddCommGroup (Fin d → ZMod N))

variable {F Base S E V : Type} [Field F] [NumberField F] [Field Base] [NumberField Base]
    [Algebra Base F] [Fintype S] {d J N : ℕ} [NeZero N]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    {R cost recv arch polyCost polyRecv polyArch : ℝ} {c s₀ : ℕ}

theorem psiRowField (a : S → (Fin d → ZMod N) → (Fin d → ℕ) → E → F)
    (h : jetRowCosts q place J a R c cost recv arch) :
    jetRowCosts (I := Multiplicative (Fin d → ZMod N)) q place J
      (fun u y => a u y.toAdd) R c cost recv arch :=
  (chosen_grid_costs (J:=J) (N:=N) q place (fun u y => a u y.toAdd) R c cost recv arch).mpr h

theorem psiRowField_pair (a : S → (Fin d → ZMod N) → (Fin d → ℕ) → F)
    (poly : S → (Fin d → ZMod N) → (Fin d → ℕ) → MvPolynomial V F)
    (data : jetRowCosts q place J (fun u y k (_ : Unit) => a u y k) R c cost recv arch)
    (pdata : jetRowCosts q place J (fun u y k m => (poly u y k).coeff m)
      R s₀ polyCost polyRecv polyArch) :
    jetRowCosts (I := Multiplicative (Fin d → ZMod N)) q place J
      (fun u y k (_ : Unit) => a u y.toAdd k) R c cost recv arch ∧
    jetRowCosts (I := Multiplicative (Fin d → ZMod N)) q place J
      (fun u y k m => (poly u y.toAdd k).coeff m) R s₀ polyCost polyRecv polyArch :=
  ⟨psiRowField q place _ data, psiRowField q place _ pdata⟩

#print axioms psiRowField_pair
end Q484.Signed.Direct
