import Q484.HeightFull.ChosenGridAct
import Q484.HeightFull.OrbitCoverInteger
namespace Q484.Height
open Q484.Upper Q484.Crystal Q484.HeightGrid
noncomputable section
variable {N d : ℕ} [NeZero N] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (expE : (ℂ × ℂ) →+ A)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (ι : B →+ A)
    (period : ∀ v : ℤ × ℤ, ι (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
      expE (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N)))
    (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ]

include period in
theorem chosenPeriodExp (n : ℤ) (x y : ZMod N) :
    expE (Ω (-(n:ℂ) * ((x.val:ℂ)/N), -(n:ℂ) * ((y.val:ℂ)/N))) =
      ι (β.symm (-(n:ZMod N) * x, -(n:ZMod N) * y)).val := by
  have h := period (-n * (x.val:ℤ), -n * (y.val:ℤ))
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val,
    mul_div_assoc] at h
  exact h.symm

theorem chosenCenterExp (n : ℤ) (x : ZMod N) :
    Complex.exp ((2 * Real.pi * Complex.I) * (-(n:ℂ) * ((x.val:ℂ)/N))) =
      algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm (-(n:ZMod N) * x)).val.toMul : L) := by
  have h := orbit_root_lift N L (-n * (x.val:ℤ))
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [h]
  congr 1
  ring

include period in
theorem chosenGridExp {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    (idx : Fin d ≃ Col I J) (D : CoordinateAut (Col I J) N)
    (x : Multiplicative (Fin d → ZMod N)) (n : ℤ) (hn : (n : ℂ) ≠ 0) :
    let w := D (x.toAdd ∘ idx.symm)
    let θ := (normalizedEquiv (n:ℂ) hn).symm (hpComplexCenter (orbitGridPerm idx D x) ∘ idx.symm)
    complexSampleArguments Ω (2 * Real.pi * Complex.I) expE θ =
      (((w .scalar).val:ℂ)/N,
       fun i => ι (β.symm (-(n:ZMod N)*w (.log i 0),-(n:ZMod N)*w (.log i 1))).val,
       fun j => algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm
         (-(n:ZMod N)*w (.center j))).val.toMul : L),
       Sum.elim (fun j => ι (β.symm (w (.moving 0 j),w (.moving 1 j))).val)
         (fun j => ι (β.symm (w (.fixed 0 j),w (.fixed 1 j))).val)) := by
  intro w θ
  unfold θ
  rw [chosenPeriodLift]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact funext fun i => chosenPeriodExp Ω expE β ι period n (w (.log i 0)) (w (.log i 1))
  · exact funext fun j => chosenCenterExp L n (w (.center j))
  · have h (a b : ZMod N) : expE (Ω ((a.val:ℂ)/N,(b.val:ℂ)/N)) = ι (β.symm (a,b)).val := by
      simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using (period (a.val,b.val)).symm
    funext j
    cases j with
    | inl j => exact h (w (.moving 0 j)) (w (.moving 1 j))
    | inr j => exact h (w (.fixed 0 j)) (w (.fixed 1 j))

#print axioms chosenGridExp
#print axioms chosenPeriodExp
#print axioms chosenCenterExp
end
end Q484.Height

