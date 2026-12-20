import Q484.HeightFull.MarkedUnitBaseBudget
import Q484.HeightFull.MarkedUnitTotal

namespace Q484.HeightFull
open Q484.Height.MarkedUnit Q484.Local Q484.AddChange Real NumberField
open scoped Classical
set_option maxHeartbeats 1500000
variable {F G : Type} [Field F] [CharZero F] [AddCommGroup G] {g₂ g₃ : F}

def MarkedFixedValue (q : (markedShort g₂ g₃).Point) (t : Fin 3 → (markedShort g₂ g₃).Point)
    (Dset : Set (markedShort g₂ g₃).Point) (z : F) : Prop :=
  z = g₂/4 ∨ z = g₃ ∨ z = (markedY q)⁻¹ ∨ (∃ x ∈ Dset, markedX x = z) ∨
    ∃ w ∈ slopeWindow q t, w ≠ 0 ∧ markedX w = z

def MarkedFixedUnit (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Fˣ)
    (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (a : Fin 4 → (markedShort g₂ g₃).Point)
    (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point) (Y₀ : G) (z : Fˣ) : Prop :=
  (∃ i, sectionUnit p κ (translatedSection W) (translatedSection_proj p W hW) (a i) Y₀ = z) ∨
    ∃ i j k r, sectionConstant p κ W hW (a i) (a j) (a k) (d i j k r) = z

theorem markedLocalTotal [NumberField F]
    (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Fˣ)
    (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (q : (markedShort g₂ g₃).Point) (t : Fin 3 → (markedShort g₂ g₃).Point)
    (a : Fin 4 → (markedShort g₂ g₃).Point)
    (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point)
    (Dset : Set (markedShort g₂ g₃).Point)
    (estimate : MarkedLocalEstimate p κ W hW q t a d Dset)
    (Y₀ Y : G) (N m : ℕ) (hN : 0 < N) (hm : m ≤ N) (eq : N • Y = m • Y₀)
    (h0 : p Y ≠ 0) (hq : p Y ≠ q) (hneg : p Y ≠ -q)
    (H L : ℝ) (f : FinitePlace F → ℝ) (g : InfinitePlace F → ℝ)
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (hcost : ∀ s, coefficientCost s f g ≤ H)
    (finX : ∀ (v : FinitePlace F) z, MarkedFixedValue q t Dset z → v z ≤ exp (f v))
    (archX : ∀ (v : InfinitePlace F) z, MarkedFixedValue q t Dset z →
      ‖v.embedding z‖ ≤ exp (g v))
    (finU : ∀ (v : FinitePlace F) z, MarkedFixedUnit p κ W hW a d Y₀ z →
      |modulus v.val z| ≤ f v)
    (archU : ∀ (v : InfinitePlace F) z, MarkedFixedUnit p κ W hW a d Y₀ z →
      |modulus (NumberField.place v.embedding) z| ≤ g v)
    (extra : jointEnvelope (fun z => ∃ w ∈ slopeWindow q t, markedX (p Y+w) = z) L) :
    jointEnvelope (fun z => (markedCoordinate p κ W hW Y : F) = z ∨
      (markedCoordinate p κ W hW Y : F)⁻¹ = z) (66*H + 7*L + 9*log (600^3*1200)) := by
  obtain ⟨l,b,hl,hb,hfin,harch,hs⟩ := extra
  have localEst (K : Type) [NormedField K] (τ : F →+* K) (D R C : ℝ)
      (hd : 0 ≤ D) (hr : 0 ≤ R) (hc : C = log (600^3*1200) ∨ IsUltrametricDist K ∧ C = 0)
      (hx : ∀ z, MarkedFixedValue q t Dset z → ‖τ z‖ ≤ exp D)
      (hu : ∀ z, MarkedFixedUnit p κ W hW a d Y₀ z → |modulus (NumberField.place τ) z| ≤ D)
      (he : ∀ w ∈ slopeWindow q t, ‖τ (markedX (p Y+w))‖ ≤ exp R) :
      |modulus (NumberField.place τ) (markedCoordinate p κ W hW Y)| ≤ 66*D + 7*R + 9*C := by
    refine estimate K τ D R C hd hr hc (hx _ (.inl rfl)) (hx _ (.inr (.inl rfl))) ?_
      (fun x h => hx _ (.inr (.inr (.inr (.inl ⟨x,h,rfl⟩)))))
      (fun w h hn => hx _ (.inr (.inr (.inr (.inr ⟨w,h,hn,rfl⟩)))))
      (fun i j k r => hu _ (.inr ⟨i,j,k,r,rfl⟩)) Y₀ Y N m hN hm eq
      (fun i => hu _ (.inl ⟨i,rfl⟩)) h0 hq hneg
      (fun w h _ => (he w h).trans (exp_le_exp.mpr (le_add_of_nonneg_left hd)))
    rw [← map_inv₀]
    exact hx _ (.inr (.inr (.inl rfl)))
  refine marked_unit_total (markedCoordinate p κ W hW Y) f g l b H L hf hg hl hb hcost hs ?_ ?_
  · intro v
    obtain ⟨K,hK,hU,hA,σ,hσ⟩ := finiteRealization F v
    have hv : NumberField.place σ.toRingHom = v.val := by
      ext x
      exact hσ x
    have he := localEst K σ.toRingHom (f v) (l v) 0 (hf v) (hl v) (.inr ⟨hU,rfl⟩)
      (fun z hz => (hσ z).le.trans (finX v z hz))
      (fun z hz => by rw [hv]; exact finU v z hz)
      (fun w hw => (hσ _).le.trans (hfin v _ ⟨w,hw,rfl⟩))
    rwa [hv,mul_zero,add_zero] at he
  · intro v
    exact localEst ℂ v.embedding (g v) (b v) _ (hg v) (hb v) (.inl rfl)
      (archX v) (archU v) (fun w hw => harch v _ ⟨w,hw,rfl⟩)

#print axioms markedLocalTotal
end Q484.HeightFull

