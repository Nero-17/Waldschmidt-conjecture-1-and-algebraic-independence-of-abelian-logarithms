import Q484.HeightFull.MarkedUnitRatioTriple
import Q484.HeightFull.MarkedUnitPairDivision
import Q484.HeightFull.MarkedUnitPointWindow
import Q484.HeightFull.MarkedUnitRatioModulus
namespace Q484.HeightFull
open Q484.Height.MarkedUnit Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 1400000
variable {F L G C : Type} [Field F] [CharZero F] [NormedField L] [AddCommGroup G] [AddCommGroup C]
  {g₂ g₃ : F}


theorem markedAnalyticLaw
    (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Fˣ) (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (σ : F →+* ℂ) {S A X Y ζ : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)
    (ι : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C) (nz : ∀ a z, proj z = ι a → a ≠ 0 → S z ≠ 0)
    (lift : ∀ a, ∃ z, proj z = ι a)
    (q : (markedShort g₂ g₃).Point) (t : Fin 3 → (markedShort g₂ g₃).Point) (hq : q ≠ 0) (hr : markedY q ≠ 0)
    (hinj : Function.Injective t) (ha : ∀ i, t i ≠ 0) (he : ∀ i, t i ≠ q)
    (hp : ∀ a z, proj z = ι a → a ≠ 0 → σ (markedX a) = X z)
    (hm : ∀ a b, validPair {0} a b → ∀ r s, proj r = ι a → proj s = ι b →
      σ (markedM a b) = ζ (r+s) - ζ r - ζ s)
    (hc : ∀ a b, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → a+q ≠ 0 → b+q ≠ 0 → a+b+q ≠ 0 →
      ∀ w x y, proj w = ι q → proj x = ι a → proj y = ι b →
      σ (sectionFactor p κ W hW a b : F) = Q484.Height.sigmaMultiply S x y w)
    (τ : F →+* L) (D R H : ℝ) (hD : 0 ≤ D) (hr' : ‖(τ (markedY q))⁻¹‖ ≤ Real.exp D)
    (place : (R = 100*Real.exp D ∧ H = Real.log (600^3*1200) + 7*D) ∨
      (IsUltrametricDist L ∧ R = Real.exp D ∧ H = 7*D)) :
    pairFactorBound p κ W hW τ (fun z => τ (markedX z)) q t R H := by
  intro u v win hu hv hs ht ht' huq hu' hvq hv'
  obtain ⟨f,g,h⟩ := sectionRatioTriple p κ W hW σ d ι proj nz lift markedX markedM q t hq
    hp hm hc u v hu hv hs ht ht' huq hu' hvq hv'
  have h₂ : (2:L) ≠ 0 := by
    rw [← map_ofNat τ 2]
    exact (map_ne_zero τ).mpr two_ne_zero
  refine ratio_modulus τ (fun z => τ (markedX z)) (fun x y => τ (markedM x y))
    q u v t (sectionFactor p κ W hW u v) (sectionFactor p κ W hW (-u) (-v))
    (τ (markedY q)) D R H hD hr' place ?_ h₂ ((map_ne_zero τ).mpr hr)
    hu hv hq hs ht ht' hinj ha he win (markedMappedMSq τ) (f.map τ) (g.map τ)
    (markedInputSlopes τ win (.inl rfl) hu hq huq (by rwa [← sub_eq_add_neg]))
    (markedInputSlopes τ win (.inr rfl) hv hq hvq (by rwa [← sub_eq_add_neg]))
  rw [← map_mul,h,map_div₀,map_mul,map_sub,map_sub,map_sub]

#print axioms markedAnalyticLaw
end Q484.HeightFull

