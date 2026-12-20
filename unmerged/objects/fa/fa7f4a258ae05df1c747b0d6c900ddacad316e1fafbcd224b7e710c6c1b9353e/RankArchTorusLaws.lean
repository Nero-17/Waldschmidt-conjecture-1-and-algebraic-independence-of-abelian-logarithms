import Q484.HeightComplex.PoleTorReceive
namespace Q484.Height
open MarkedProjection MarkedUnit Q484.HeightDisk
set_option maxHeartbeats 1600000
variable {B A F T L G : Type} [AddCommGroup B] [AddCommGroup A]
  [NormedField F] [CharZero F] [AddCommGroup T] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G]

theorem rankArchTorusLaws (D : SigmaExtension A F) (φ : B →+ A) (b : B)
    (p : T →+ B) (κ : p.ker ≃+ Additive Fˣ) (S : B → T) (hs : ∀ c, p (S c) = c)
    (ψ : T →+ D.Point (φ b))
    (proj : ∀ y, (ψ y).base = φ (p y))
    (ker : ∀ a, ψ (κ.symm a).val = ⟨0,a⟩)
    (lift : G →+ T) (good : G → Prop) (R : G)
    (sec : ∀ g, good g ∨ g = R →
      ψ (S (p (lift g))) = D.zeroSection (φ b) (φ (p (lift g))))
    (f : F →+* ℂ) (σ : F →+* L) (H : Subtype good → PowerSeries F)
    (U X Y : PowerSeries F) (V : G → L) (s : F) (xq yq : L) (prime : ℕ)
    (receive : ReceiveLaw f σ H U X Y (fun a => V a.val) (σ s) xq yq prime)
    (chord : ∀ a c (ha : good a) (hc : good c) (hac : good (a+c)),
      ∃ xr yr slope : F, ‖σ xr‖ ≤ (prime:ℝ)^2 ∧
      clearedChord f (H ⟨a,ha⟩) (H ⟨c,hc⟩) (H ⟨a+c,hac⟩) U X Y xr yr slope ∧
      σ ((D.μ (φ (p (lift a))) (φ (p (lift c))) (φ b)).toMul : F) =
        (-(σ slope + (σ yr-yq)/(2*(σ xr-xq))))⁻¹)
    (a : G) (ha : good a) (hra : good (R+a))
    (m w v : L) (hs₀ : σ s ≠ 0) (hm : m ≠ 0)
    (mu : σ ((D.μ (φ (p (lift R))) (φ (p (lift a))) (φ b)).toMul : F) = (-m)⁻¹)
    (hv : V (R+a) = w * V a / (-σ s*m))
    (base : σ (s * (markedCoordinate p κ S hs (lift R) : F)) / w = v) :
    let ρ := fun u => s * (markedCoordinate p κ S hs (lift u) : F)
    (∀ u, good u → σ (ρ u) / V u ≠ 0) ∧
    (∀ u t, good u → good t → good (u+t) →
      σ (ρ (u+t)) / V (u+t) = σ (ρ u) / V u * (σ (ρ t) / V t)) ∧
    ∃ u, good u ∧ σ (ρ (R+u)) / V (R+u) = v * (σ (ρ u) / V u) := by
  intro ρ
  let usable := fun y => ψ (S (p y)) = D.zeroSection (φ b) (φ (p y))
  refine ⟨?_,?_,a,ha,?_⟩
  · intro u hu
    have hz : V u ≠ 0 := norm_ne_zero_iff.mp ((receive.1 ⟨u,hu⟩).trans_ne one_ne_zero)
    exact div_ne_zero (by
      dsimp only [ρ]
      rw [map_mul]
      exact mul_ne_zero hs₀ (fun h => (markedCoordinate p κ S hs (lift u)).ne_zero (σ.injective (h.trans (map_zero σ).symm)))) hz
  · intro u t hu ht hut
    obtain ⟨x,y,l,hx,he,hμ⟩ := chord u t hu ht hut
    dsimp only [ρ]
    rw [map_add lift,map_mul σ,map_mul σ,map_mul σ]
    exact hpTorReceiveMul D φ b p κ S hs ψ proj ker (lift u) (lift t) usable
      (fun _ h => h) (sec _ (.inl hu)) (sec _ (.inl ht))
      (by rw [← map_add]; exact sec _ (.inl hut)) receive ⟨u,hu⟩ ⟨t,ht⟩ ⟨u+t,hut⟩ x y l hx he hμ
  · dsimp only [ρ]
    rw [← base,map_add lift,map_mul σ,map_mul σ,map_mul σ]
    exact hpTorGaussMul D φ b p κ S hs ψ proj ker (lift R) (lift a) usable
      (fun _ h => h) (sec _ (.inr rfl)) (sec _ (.inl ha))
      (by rw [← map_add]; exact sec _ (.inl hra)) σ (σ s) m w (V a) (V (R+a)) hs₀ hm mu hv
#print axioms rankArchTorusLaws
end Q484.Height

