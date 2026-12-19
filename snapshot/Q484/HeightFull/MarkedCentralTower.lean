import Q484.HeightFull.FixedMarkedCentral
import Q484.HeightComplex.PoleTorus
namespace Q484.Height
open ComplexFactor MarkedProjection Q484.Crystal Q484.Mixed MarkedUnit
variable {I : Type} [LinearOrder I]

theorem markedCentralTower {L : Type} [Field L] (ι : L →+* ℂ)
    (a : ∀ i : I, upperMarks i → Lˣ)
    (E : EllipticChart (Labels (upperMarks (I := I))))
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods E.S Λ quasi) (z t : I → ℂ) :
    ∃ γ : PairIndex I → ℂ, ∀ {F B Z R : Type} [Field F] [Algebra L F] [AddCommGroup B]
      (σ : F →+* ℂ), (∀ x, σ (algebraMap L F x) = ι x) →
      ∀ {T : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (T i j)]
      (π : ∀ i j, T i j →+ B) (κ : ∀ i j, (π i j).ker ≃+ Additive Fˣ)
      (S : ∀ i j, B → T i j) (hs : ∀ i j b, π i j (S i j b) = b)
      (lift : ∀ i j, Z → T i j) (P : Z),
      (∀ i j, (markedCoordinate (π i j) (κ i j) (S i j) (hs i j) (lift i j P) : F) =
        algebraMap L F (a i j : L)) →
      ∀ (r : R) (Y : Bool → Fin 2 → B) (i : I) (j : upperMarks i),
      σ (hpMarkedTor π κ S hs lift r P Y (.inl i) j) * sigmaInverse E.S (z i) (E.q (.inl i) j) =
        Complex.exp (centerExtend γ (.inl i) j - t i * E.q (.inl i) j) := by
  obtain ⟨γ,hγ⟩ := fixedMarkedCentral ι a E h z t
  refine ⟨γ, ?_⟩
  intro F B Z R fld alg group σ hσ T inst π κ S hs lift P hp r Y i j
  change σ (markedCoordinate (π i j) (κ i j) (S i j) (hs i j) (lift i j P) : F) * _ = _
  rw [hp, hσ, hγ]

#print axioms markedCentralTower
end Q484.Height
