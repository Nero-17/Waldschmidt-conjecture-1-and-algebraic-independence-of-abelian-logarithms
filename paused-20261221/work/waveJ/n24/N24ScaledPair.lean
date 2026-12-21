import Q484.JointCrystal.CurveKummer

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine

variable {I K : Type} [Field K] (E E₀ : WeierstrassCurve.Affine K)
  (L : Type) [Field L] [Algebra K L] [DecidableEq L] [DecidableEq K]
  (p : ℕ) [Fact p.Prime]

/- A single lift fixes both pure pairs and moves every scaled division
point by its prescribed translation. The scale may have either sign. -/
set_option maxHeartbeats 1200000 in
theorem curveKummer_pair_scaled
    (basis : killedBy p (Point (E.baseChange L)) ≃+ (ZMod p × ZMod p))
    (P : I → E.Point) (q : Nat.Primes → ℕ → I → Point (E.baseChange L))
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint E L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (div : Function.Surjective (fun a : Point (E.baseChange L) => p • a))
    (finiteIndex : 0 < (adelicKummerMap E L P q hq step).range.index)
    (large : (adelicKummerMap E L P q hq step).range.index < p)
    (ht : (2 : ZMod p) ≠ 0)
    (s : L ≃ₐ[K] L) (hs₀ : s ∈ weierstrassKernel E₀ L p)
    (hs : letI := weierstrassAction E L
          ∀ z : killedBy p (Point (E.baseChange L)), s • z.val = -z.val)
    (a : ℤ) (ha : (a : ZMod p) ≠ 0)
    (u : I → ZMod p × ZMod p) :
    letI := weierstrassAction E L
    let l : Nat.Primes := ⟨p, Fact.out⟩
    ∃ h : curveKernelPair E E₀ L p, ∀ i,
      h.val • (a • q l 0 i) - a • q l 0 i = (basis.symm (u i)).val := by
  letI := weierstrassAction E L
  let l : Nat.Primes := ⟨p, Fact.out⟩
  let v : I → ZMod p × ZMod p := fun i => ((u i).1 / a, (u i).2 / a)
  obtain ⟨h, hh⟩ := curveKummer_pair E E₀ L p basis P q hq step div
    finiteIndex large ht s hs₀ hs v
  refine ⟨h, fun i => ?_⟩
  have hv : a • v i = u i := by
    apply Prod.ext <;> simp [v, zsmul_eq_mul] <;> field_simp
  let act : Point (E.baseChange L) →+ Point (E.baseChange L) :=
    { toFun := fun z => h.val • z
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  change act (a • q l 0 i) - a • q l 0 i = _
  rw [map_zsmul, ← smul_sub]
  change a • (h.val • q l 0 i - q l 0 i) = _
  rw [hh i, ← hv, map_zsmul] <;> rfl

end Q484.JointCrystal
