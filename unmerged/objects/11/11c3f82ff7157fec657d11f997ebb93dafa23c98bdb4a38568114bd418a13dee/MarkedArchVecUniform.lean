import Q484.HeightFull.MarkedArchVecOrbit
import Q484.HeightFull.MarkedArchVecPeriod
import Q484.HeightFull.MarkedArchAvoid
namespace Q484.HeightFull
open Filter Topology Q484.Height
set_option maxHeartbeats 1200000
variable {G H B : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup B]

theorem markedArchVecUniform (expV : ℂ × ℂ →+ G) (u : ℂ →+ H) (emb : B →+ H)
    (sectionV : H → G) (inc : ℂ →+ G) (ζ : ℂ → ℂ)
    (ch : ∀ a b, u a ≠ 0 → expV (a,b + ζ a) = sectionV (u a) + inc b)
    (P : FW.Periods) (lam eta : ℤ × ℤ →+ ℂ)
    (eq : ∀ k, lam k = FW.period P k)
    (exactness : ∀ z, u z = 0 ↔ ∃ k, lam k = z)
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (periodV : ∀ k, expV (lam k,eta k) = 0)
    (proj : ∀ a b, expV (a,b) = 0 → u a = 0)
    (surj : ∀ b, ∃ z, u z = emb b)
    (Z T : ℂ) (reg : ∀ p, u p ≠ 0 → ContinuousAt ζ p)
    (pole : ∀ p, u p = 0 → ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)*ζ z = g z)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N r : ℕ), 0 < N → r ≤ N →
    ∀ b, archAway u emb (δ/N) b →
    ∀ v : ℂ, N • (sectionV (emb b) + inc v) = r • expV (Z,T) → ‖v‖ ≤ C * N := by
  obtain ⟨L,hL⟩ := markedArchVecPeriod expV u P lam eta eq exactness vertical periodV proj
  obtain ⟨K,hK,hcov⟩ := hpPeriodDomain P
  obtain ⟨C,hC,h⟩ := markedArchVecGrid expV u sectionV inc ζ ch L hL Z T K {p | u p = 0} hK
    (fun p _ => reg p) (fun p _ => pole p) hd hd1
  refine ⟨C,hC,?_⟩
  intro N r hn hr b hb v hv
  obtain ⟨w,hw⟩ := surj b
  obtain ⟨k,hk⟩ := hcov w
  have he : u (w + FW.period P k) = emb b := by
    rw [map_add,hw,(exactness _).mpr ⟨k,eq k⟩,add_zero]
  have hz : u (w + FW.period P k) ≠ 0 := by
    rw [he]
    intro he'
    have h0 := hb 0 (by rw [map_zero,he'])
    rw [norm_zero] at h0
    exact (show (0:ℝ) < δ / N by positivity).not_ge h0
  refine h N r hn hr _ hk hz ?_ v (by rw [he]; exact hv)
  intro p hp
  apply hb
  rw [map_sub,he,show u p = 0 from hp,sub_zero]
#print axioms markedArchVecUniform
end Q484.HeightFull
