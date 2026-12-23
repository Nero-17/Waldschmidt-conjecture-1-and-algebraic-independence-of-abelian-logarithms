import Q484Recovery072
import Q484.Spectral.FlatPlane
import Q484.Spectral.LastGeometry
import Q484.Spectral.PlaneScaleBounds
import Q484.Spectral.GaussianLaurent
namespace Q484.Spectral
open Q484.Tensor Q484.Unnumbered20 Real
open scoped Classical
set_option maxHeartbeats 2400000

theorem sameProbe072 {s d t : ℕ} {C H : Type} [Fintype C] [Fintype H]
    [DecidableEq C] [DecidableEq H]
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    {δ : Set (ℝ × ℝ) → ℝ} (F : FlatCost (finiteHullExtension δ))
    (same : F.cost = f.cost)
    (hull : ∀ A B, convexHull ℝ A = convexHull ℝ B →
      finiteHullExtension δ A = finiteHullExtension δ B)
    (triple : ∀ p q r, finiteHullExtension δ {p,q,r} =
      (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2)
    (U c h w γ : ℝ) (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U)
    (hc : log (Fintype.card C) / log 2 ≤ c)
    (hh : log (Fintype.card H) / log 2 ≤ h)
    (g : GaussianInt →+* ℂ) (l m r : ℕ) (z : ℂ) (hz : z ≠ 0)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) (Polynomial GaussianInt))
    (R : Matrix (C × H) (EndIndex s d) (Polynomial GaussianInt))
    (L : Matrix (EndIndex s d) (C × H) (Polynomial GaussianInt)) :
    let a := finiteHullExtension δ (Set.range (chainPosition s U))
    let ap : 0 < finiteHullExtension δ (Set.range (extendedPosition s U)) := by
      rw [projectedScale hs hu hsize hull]
      exact (planeScaleBounds hs hu hsize _ hull triple).1
    let Q := F.plane.atSites _ (extendedPosition s U) (extendedPosition_injective hs hu hsize) ap
    let V := fun u i => (M u i).map (gaussianEval g m z)
    let A := R.map (gaussianEval g r z)
    let B := L.map (gaussianEval g l z)
    let e := edgeExpense s (stationAbscissa s U) U c h
    (∀ j : Fin s, Q.value (transferInput s d C H) (chainFactor V A B (.inl j)) ≤
      exp (e j.rev.val * log 2 / a)) →
    (t : ℝ) * ((∑ i : Fin (s+1), e i.val) + γ / 2) ≤ w →
    ProbeNormal f.cost (extendedPosition s U) Q a ∧
    (∀ i j, z^r * A i j = Polynomial.eval₂RingHom g z (R i j)) ∧
    (∀ i j, z^l * B i j = Polynomial.eval₂RingHom g z (L i j)) ∧
    Q.value (transferInput s d C H) (chainFactor V A B (.inr false)) ≤ 1 ∧
    Q.value (transferInput s d C H) (chainFactor V A B (.inr true)) ≤ exp (e s * log 2 / a) ∧
    Q.value (extendedBasis s d t) (extendTensor (chainOutput V A B)) ≤
      exp ((w - t * γ / 2) * log 2 / a) := by
  intro a ap Q V A B e step saving
  have hn : ProbeNormal f.cost (extendedPosition s U) Q a := by
    have hn := F.atNormal (extendedPosition s U) (extendedPosition_injective hs hu hsize) ap
    change ProbeNormal F.cost (extendedPosition s U) Q
      (finiteHullExtension δ (Set.range (extendedPosition s U))) at hn
    rw [same, projectedScale hs hu hsize hull] at hn
    exact hn
  have cancel (n : ℕ) (p : Polynomial GaussianInt) :
      z^n * gaussianEval g n z p = Polynomial.eval₂RingHom g z p := by
    rw [gaussianEval, zpow_neg, zpow_natCast, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hz), one_mul]
  obtain ⟨dc,dh,hp,hl⟩ := lastGeometry hs hu hsize
  refine ⟨hn,fun i j => cancel r (R i j),fun i j => cancel l (L i j),?_⟩
  exact recovery072 (t := t) f hf hs (stationAbscissa s U) U c h hn
    (planeScaleBounds hs hu hsize _ hull triple).1 V A B hc hh hp hl
    ((f.short _ _).trans dc.le) ((f.short _ _).trans dh.le) w γ step saving
end Q484.Spectral
