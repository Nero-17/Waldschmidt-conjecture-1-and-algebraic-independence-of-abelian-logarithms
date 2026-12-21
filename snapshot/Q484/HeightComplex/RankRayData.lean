import Q484.HeightComplex.RankRayPeriod
import Q484.HeightFull.MarkedArchSigma

namespace Q484.Height
open Q484.HeightFull Q484.HeightGrid Q484.HeightDisk Q484.HeightComplex PowerSeries
attribute [local instance] MarkedArchSigmaData.group
variable {A F L : Type} [AddCommGroup A] [NormedField F] [CharZero F] [NormedField L] [CharZero L]
  {f : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {log : A → ℂ}

theorem rankRayData (d : MarkedArchSigmaData f g₂ x y S log)
    (σ : F →+* L) (a : A) (ha : a ≠ 0) (r t : ℂ) (hr : d.proj r = d.emb a)
    (bi : F) (hi : f bi = t-d.ζ r)
    (Λ : PeriodPair) (ex : d.X = Λ.weierstrassP) (ey : d.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt d.ζ (-Λ.weierstrassP w) w)
    (M : PowerSeries F) (hf : ShortSeries (PowerSeries.map f M) (fun q => q^2 * Λ.weierstrassP q))
    (hg : f g₂ = Λ.g₂) (P : PowerSeries L) (hσ : PowerSeries.map σ M = P)
    {u v w : ℕ → L} (jet : HJet u v w (σ g₂))
    (hx : σ (x a) = u 0) (hy : σ (y a) = v 0) (hb : σ bi = w 0) (z q : L) :
    rayLeft (X * sigmaSeries P) (hExpSeries (hJetKernel u (w 0))) z q =
      rayRight (X * sigmaSeries P) (hExpSeries (hJetKernel u (w 0))) z q := by
  have disc := d.disc
  rw [ex,ey] at disc
  have hd : Differentiable ℂ S := by
    intro w
    by_cases h : S w = 0
    · exact Classical.byContradiction fun hn => d.periods.simple w h (deriv_zero_of_not_differentiableAt hn)
    exact (disc.ds w trivial h).differentiableAt
  have eq := hf.eq (shortLaurent_series disc ((short_sigma_near disc).mono dz))
    (Filter.Eventually.of_forall fun _ => rfl)
  exact rankRayPeriod f σ g₂ Λ disc hd d.periods.simple zero dz hg M P eq hσ r t
    (d.nz _ _ hr ha) (x a) (y a) bi ((d.hp _ _ hr ha).trans (congrFun ex r))
    ((d.hy _ _ hr ha).trans (congrFun ey r)) hi jet hx hy hb z q

#print axioms rankRayData
end Q484.Height

