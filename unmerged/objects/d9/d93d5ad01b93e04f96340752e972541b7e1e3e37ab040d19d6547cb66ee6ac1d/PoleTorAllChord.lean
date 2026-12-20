import Q484.HeightComplex.PoleTorChord
namespace Q484.Height
open Q484.HeightFull Q484.HeightGrid Q484.HeightDisk PowerSeries
attribute [local instance] MarkedArchSigmaData.group
set_option maxHeartbeats 1600000
variable {A F L B G T : Type} [AddCommGroup A] [NormedField F] [CharZero F] [NormedField L]
  [AddCommGroup B] [AddCommGroup G] [AddCommGroup T]
  {f : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {log : A → ℂ}

theorem hpTorAllChord (d : MarkedArchSigmaData f g₂ x y S log)
    (D : SigmaExtension A F)
    (realize : ∀ a b c, f ((D.μ a b c).toMul : F) = sigmaMultiply S (log a) (log b) (log c))
    (σ : F →+* L) (φ : B →+ A) (p : T →+ B) (lift : G →+ T) (b : B) (good : G → Prop)
    (mark : φ b ≠ 0) (nz : ∀ a, good a → φ (p (lift a)) ≠ 0)
    (away : ∀ a, good a → φ (p (lift a)) + φ b ≠ 0)
    (z t : Subtype good → ℂ) (β : Subtype good → F)
    (proj : ∀ a, d.proj (z a) = d.emb (φ (p (lift a.val))))
    (coord : ∀ a, f (β a) = t a - d.ζ (z a))
    (add : ∀ a c (ha : good a) (hc : good c) (hac : good (a+c)), ∃ w,
      z ⟨a+c,hac⟩ = z ⟨a,ha⟩ + z ⟨c,hc⟩ + d.Λ w ∧
      t ⟨a+c,hac⟩ = t ⟨a,ha⟩ + t ⟨c,hc⟩ + d.quasi w)
    (Λ : PeriodPair) (ex : d.X = Λ.weierstrassP) (ey : d.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt d.ζ (-Λ.weierstrassP w) w)
    (M : PowerSeries F) (hf : ShortSeries (PowerSeries.map f M) (fun q => q^2 * Λ.weierstrassP q))
    (hg : f g₂ = Λ.g₂) (prime : ℕ)
    (bound : ∀ a, good a → ‖σ (x (φ (p (lift a))))‖ ≤ (prime:ℝ)^2)
    (xq yq : L) (hx : σ (x (φ b)) = xq) (hy : σ (y (φ b)) = yq)
    (hne : ∀ a, good a → σ (x (φ (p (lift a)))) ≠ xq) :
    let H := fun a : Subtype good => initialH M (x (φ (p (lift a.val)))) (y (φ (p (lift a.val)))) (β a) g₂
    ∀ a c (ha : good a) (hc : good c) (hac : good (a+c)),
      ∃ xr yr slope : F, ‖σ xr‖ ≤ (prime:ℝ)^2 ∧
      clearedChord f (H ⟨a,ha⟩) (H ⟨c,hc⟩) (H ⟨a+c,hac⟩) (sSeries M) M (C (-2)*ySeries M) xr yr slope ∧
      σ ((D.μ (φ (p (lift a))) (φ (p (lift c))) (φ b)).toMul : F) =
        (-(σ slope + (σ yr-yq)/(2*(σ xr-xq))))⁻¹ := by
  intro H a c ha hc hac
  obtain ⟨w,hz,ht⟩ := add a c ha hc hac
  have e : φ (p (lift (a+c))) = φ (p (lift a)) + φ (p (lift c)) := by
    rw [map_add,map_add,map_add]
  have hn := nz _ hac
  have ho := away _ hac
  have hb := bound _ hac
  have hu := hne _ hac
  rw [e] at hn ho hb hu
  have result := hpTorChord d D realize σ _ _ _ (nz a ha) (nz c hc) mark hn (away c hc)
    (away a ha) ho _ _ _ _ _ _ w (proj ⟨a,ha⟩) (proj ⟨c,hc⟩) hz ht _ _ _
    (coord ⟨a,ha⟩) (coord ⟨c,hc⟩) (coord ⟨a+c,hac⟩) Λ ex ey zero dz M hf hg prime hb xq yq hx hy hu
  rw [← e] at result
  exact result

#print axioms hpTorAllChord
end Q484.Height
