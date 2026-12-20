import Q484.HeightComplex.PoleTorGaussFirst
import Q484.HeightFull.HJetComplexLaw
namespace Q484.Height
open Q484.HeightFull Q484.HeightGrid Q484.HeightDisk PowerSeries
attribute [local instance] MarkedArchSigmaData.group
set_option maxHeartbeats 2500000
variable {A F L : Type} [AddCommGroup A] [NormedField F] [CharZero F] [NormedField L]
  {f : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {log : A → ℂ}

theorem hpTorChord (d : MarkedArchSigmaData f g₂ x y S log)
    (D : SigmaExtension A F)
    (realize : ∀ a b c, f ((D.μ a b c).toMul : F) = sigmaMultiply S (log a) (log b) (log c))
    (σ : F →+* L) (a b c : A) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a+b ≠ 0) (hbc : b+c ≠ 0) (hac : a+c ≠ 0) (ht : a+b+c ≠ 0)
    (r s z t u v : ℂ) (w : ℤ × ℤ)
    (hr : d.proj r = d.emb a) (hs : d.proj s = d.emb b)
    (hz : z = r+s+d.Λ w) (hv : v = t+u+d.quasi w)
    (bi bj bk : F) (hi : f bi = t-d.ζ r) (hj : f bj = u-d.ζ s) (hk : f bk = v-d.ζ z)
    (Λ : PeriodPair) (ex : d.X = Λ.weierstrassP) (ey : d.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt d.ζ (-Λ.weierstrassP w) w)
    (M : PowerSeries F) (hf : ShortSeries (PowerSeries.map f M) (fun q => q^2 * Λ.weierstrassP q))
    (hg : f g₂ = Λ.g₂) (prime : ℕ) (bound : ‖σ (x (a+b))‖ ≤ (prime:ℝ)^2)
    (xq yq : L) (hx : σ (x c) = xq) (hy : σ (y c) = yq)
    (hne : σ (x (a+b)) ≠ xq) :
    ∃ xr yr slope : F, ‖σ xr‖ ≤ (prime:ℝ)^2 ∧
      clearedChord f (initialH M (x a) (y a) bi g₂) (initialH M (x b) (y b) bj g₂)
        (initialH M (x (a+b)) (y (a+b)) bk g₂) (sSeries M) M (C (-2)*ySeries M) xr yr slope ∧
      σ ((D.μ a b c).toMul : F) = (-(σ slope + (σ yr-yq)/(2*(σ xr-xq))))⁻¹ := by
  have first := hpTorGaussFirst d a b ha hb hab r s z t u v w hr hs hz hv bi bj bk hi hj hk
  have he : d.proj (r+s) = d.emb (a+b) := by rw [map_add,hr,hs,map_add]
  have sr := d.nz _ _ hr ha
  have ss := d.nz _ _ hs hb
  have sk := d.nz _ _ he hab
  have hl := (d.slopeValue a b r s hr hs ha hb).symm
  rw [first] at hl
  have hsum : f bk = t+u-d.ζ (r+s) := by
    rw [coverSlope_eq d.disc d.periods.simple _ _ sr ss sk,map_sub,map_add,hi,hj] at hl
    linear_combination -hl
  refine ⟨x (a+b),y (a+b),bi+bj-bk,bound,?_,?_⟩
  · have disc := d.disc
    rw [ex,ey] at disc hl
    have frame (P : A) (l m : ℂ) (B : F) (pr : d.proj l = d.emb P)
        (nz : P ≠ 0) (eq : f B = m-d.ζ l) :=
      shortSeries_initialH Λ disc d.periods.simple zero dz m (d.nz _ _ pr nz) f M hf
        (x P) (y P) B g₂ hg ((d.hp _ _ pr nz).trans (congrFun ex l))
        ((d.hy _ _ pr nz).trans (congrFun ey l)) eq
    have hu := short_actual_series disc ((short_sigma_near disc).mono dz) hf
    have hB : PowerSeries.map f (C (-2)*ySeries M) = C (-2)*ySeries (PowerSeries.map f M) := by
      rw [map_mul,map_C,map_neg,map_ofNat,series_y_map]
    unfold clearedChord
    rw [d.hp _ _ he hab,d.hy _ _ he hab,ex,ey,hl,series_s_map,hB]
    exact short_chord_form (s := fun q => -2 * Λ.weierstrassP q / Λ.derivWeierstrassP q)
      disc d.periods.simple r s t u sr ss sk (frame a r t bi hr ha hi) (frame b s u bj hs hb hj)
      (frame (a+b) (r+s) (t+u) bk he hab hsum) hu.2.1 hf hu.1
  · apply hpTorGaussMu d D realize σ a b c ha hb hc hab hbc hac ht
    simpa only [map_sub,map_add] using hpTorGaussSlope σ g₂ x y a b c bi bj bk xq yq hx hy hne first

#print axioms hpTorChord
end Q484.Height

