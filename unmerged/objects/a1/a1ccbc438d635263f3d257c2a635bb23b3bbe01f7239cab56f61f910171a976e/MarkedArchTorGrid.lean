import Q484.HeightFull.MarkedArchTor
import Q484.HeightComplex.PoleTorus
namespace Q484.Height.SigmaExtension
open MarkedProjection
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

theorem markedArchTorGrid (S : ℂ → ℂ) {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi) (g : ℂ →ₗ[ℝ] ℂ) (hg : ∀ v, g (Λ v) = quasi v)
    (w z₀ c : ℂ) (hw' : S w ≠ 0) (K : Set ℂ) (hK : IsCompact K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {A F C B I R Z : Type} [AddCommGroup A] [AddCommGroup C]
      [Field F] [Algebra F ℂ] [AddCommGroup B] [AddCommGroup Z]
      {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, AddCommGroup (T i j)]
      (E : SigmaExtension A F) (ι : A →+ C) (u : ℂ →+ C)
      (log : A → ℂ) (_law : ∀ a, u (log a) = ι a)
      (_realize : ∀ a b d, algebraMap F ℂ ((E.μ a b d).toMul : F) =
        sigmaMultiply S (log a) (log b) (log d))
      (_exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
      (π : ∀ i j, T i j →+ B) (κ : ∀ i j, (π i j).ker ≃+ Additive Fˣ)
      (s : ∀ i j, B → T i j) (hs : ∀ i j b, π i j (s i j b) = b)
      (lift : ∀ i j, Z → T i j) (i : I) (j : J i)
      (b : A) (_hw : ι b = u w) (f : Z →+ E.Point b)
      (v₀ : Z), ι (f v₀).base = u z₀ →
      algebraMap F ℂ ((f v₀).value.toMul : F) = c →
      ∀ (n r : ℕ), 0 < n → r ≤ n → ∀ (v : Z) (z : ℂ) (a : R) (Y : Bool → Fin 2 → B),
      n • v = r • v₀ → ι (f v).base = u z →
      hpMarkedTor π κ s hs lift a v Y (.inl i) j = ((f v).value.toMul : F) →
      z ∈ K → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ {t | S t = 0}, ε ≤ ‖z-p‖) →
      (∀ p ∈ {t | S (t+w) = 0}, ε ≤ ‖z-p‖) →
      let t := hpMarkedTor π κ s hs lift a v Y (.inl i) j
      ‖algebraMap F ℂ t‖ ≤ M/ε ∧ ‖algebraMap F ℂ t⁻¹‖ ≤ M/ε := by
  obtain ⟨M,hM,bound⟩ := markedArchTor S h g hg w z₀ c hw' K hK
  refine ⟨M,hM,?_⟩
  intro A F C B I R Z _ _ _ _ _ _ J T _ E ι u log law realize exactness π κ s hs lift i j
    b hw f v₀ hz₀ hc n r hn hr v z a Y hv hz ht hk ε he he' h₀ h₁
  dsimp only
  rw [ht,map_inv₀]
  exact bound E ι u log law realize exactness b hw (f v₀) hz₀ hc n r hn hr (f v) z
    (by rw [← map_nsmul,hv,map_nsmul]) hz hk ε he he' h₀ h₁

#print axioms markedArchTorGrid
end Q484.Height.SigmaExtension
