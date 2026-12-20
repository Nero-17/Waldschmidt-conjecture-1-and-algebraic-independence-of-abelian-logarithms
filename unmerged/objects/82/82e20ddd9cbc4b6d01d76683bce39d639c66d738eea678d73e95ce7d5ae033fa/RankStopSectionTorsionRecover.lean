import Q484.HeightFull.RankStopSectionTorsionCenter
import Q484.HeightFull.RankStopDivision
namespace Q484.Height
open ComplexFactor MarkedProjection Q484.HeightFull
variable {I U H A L C : Type} [LinearOrder I] [AddCommGroup U] [AddCommGroup H]
  [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup C]
    {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
theorem rankStopSectionTorsionRecover {N : ℕ} [NeZero N] (D : SigmaExtension A L)
    (V : D.model.Coordinates ι u Λ η)
    (φ : H →+ A) (π : I → U →+ H) (mark : ∀ i : I, upperMarks i → H)
    {Tor : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (Tor i j)]
    (πT : ∀ i j, Tor i j →+ H) (κ : ∀ i j, (πT i j).ker ≃+ Additive Lˣ)
    (S : ∀ i j, H → Tor i j) (hs : ∀ i j b, πT i j (S i j b) = b)
    (liftT : ∀ i j, U →+ Tor i j)
    (projT : ∀ i j x, πT i j (liftT i j x) = π i x)
    (hμ : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change πT i j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i j)))
    (β : killedBy N H ≃+ ZMod N × ZMod N) (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (old : killedBy N U ≃+ TorsionCoords I N)
    (row : ∀ x i, π i (old.symm x).val = (β.symm (x.1 i)).val)
    (col : ∀ x, (old x).1 = 0 → ∀ i j, liftT i j x.val =
      ((κ i j).symm (root ((old x).2 ⟨(i,j.val),j.property⟩)).val).val)
    (hβ : ∀ v : ℤ × ℤ, ι (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = u (Λ v / N))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    (inj : Function.Injective ι)
    (q : ∀ i, upperMarks i → ℂ) (hp : ∀ i j, ι (φ (mark i j)) = u (q i j))
    (exactness : ∀ z, u z = 0 ↔ ∃ v, Λ v = z)
    (log : A → ℂ) (law : ∀ x, u (log x) = ι x)
    (mult : ℕ) (cop : mult.Coprime N) (R Q : U) (hQ : N • Q = R) (hmark : ∀ i j, π j.val R = mark i j)
    (z t : I → ℂ) (γ : PairIndex I → ℂ) (hz : ∀ i, ι (φ (π i R)) = u (z i)) :
    let lift := fun i j => (D.sectionLift (φ (mark i j)) (πT i j) (κ i j) (S i j) (hs i j) φ (hμ i j)).comp (liftT i j)
    (∀ i j, V.value (φ (mark i j)) (lift i j (mult • R)) (mult • z i) (q i j) =
      Complex.exp (centerExtend γ (.inl i) j - t i * q i j)) →
    ∃ basis : killedBy N U ≃+ TorsionCoords I N,
      (∀ x i, π i (basis.symm x).val = (β.symm (x.1 i)).val) ∧
      (∀ x, (basis x).1 = 0 → ∀ i j, lift i j x.val =
        D.model.j (φ (mark i j)) (root ((basis x).2 ⟨(i,j.val),j.property⟩)).val) ∧
      (∀ i j (x : TorsionCoords I N) (v : ℤ × ℤ), ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
        V.value (φ (mark i j)) (lift i j (basis.symm x).val) (Λ v / N) (q i j) =
          Complex.exp (-(η v * (q i j / N)) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
            (2 * Real.pi * Complex.I / N))) ∧
      (∀ i j, q i j = N • (q i j / N)) ∧
      ∃ Q₀ Q' : U, N • Q₀ = R ∧ Q' = mult • Q₀ ∧ N • Q' = mult • R ∧ (∀ i, ι (φ (π i Q')) = u ((mult • z i) / N)) ∧
      ∀ i j, V.value (φ (mark i j)) (lift i j Q') ((mult • z i) / N) (q i j) =
        Complex.exp (centerExtend γ (.inl i) j / N - t i / N * q i j) := by
  intro lift base
  obtain ⟨basis,hr,hc,ht,hd,Q',hQ',hq',center⟩ := rankStopSectionTorsionCenter
    D V φ π mark πT κ S hs liftT projT hμ β root old row col hβ hroot inj q hp exactness
    log law mult R Q hQ hmark z t γ hz base
  obtain ⟨Q₀,hQ₀,hmul⟩ := rankStopDivision cop R Q' hQ'
  exact ⟨basis,hr,hc,ht,hd,Q₀,Q',hQ₀,hmul.symm,hQ',hq',center⟩
#print axioms rankStopSectionTorsionRecover
end Q484.Height
