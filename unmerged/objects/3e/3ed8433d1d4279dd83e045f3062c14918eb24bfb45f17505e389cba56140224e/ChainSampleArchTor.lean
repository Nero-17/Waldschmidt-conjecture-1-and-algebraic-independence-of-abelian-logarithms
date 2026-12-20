import Q484.HeightFull.MarkedArchTorRows
import Q484.SingleCrystal.ChainSampleArchRatio
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

theorem curveSampleArchTor {J T : Type} [Fintype J] [AddCommGroup T]
    (π : ℂ →+ T) (M : Set ℂ) (hM : IsCompact M)
    (cover : ∀ t, ∃ z ∈ M, π z = t) (S : ℂ → ℂ) {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi) (hz : ∀ z, S z = 0 → π z = 0)
    (exactness : ∀ t, π t = 0 ↔ ∃ a, Λ a = t)
    (g : ℂ →ₗ[ℝ] ℂ) (hg : ∀ v, g (Λ v) = quasi v)
    (w z₀ c s : J → ℂ) (hw' : ∀ j, S (w j) ≠ 0)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {F Z A E : Type} [Field F] [AddCommGroup Z]
    [AddCommGroup A] [AddCommGroup E] (τ : F →+* ℂ)
    (D : SigmaExtension A F) (ι : A →+ T) (log : A → ℂ)
    (_law : ∀ a, π (log a) = ι a)
    (_realize : ∀ a b d, τ ((D.μ a b d).toMul : F) =
      sigmaMultiply S (log a) (log b) (log d))
    (b : J → A) (f : ∀ j, Z →+ D.Point (b j))
    (P : Z) (emb : E →+ T) (mark : J → E) (x : E)
    (a Y : J → F) (N m : ℕ) (v : Z), 0 < N → m ≤ N → N • v = m • P →
    (∀ j, ι (b j) = π (w j)) →
    (∀ j, ι (f j P).base = π (z₀ j)) →
    (∀ j, τ ((f j P).value.toMul : F) = c j) →
    (∀ j, τ (a j) = s j) →
    (∀ j, ι (f j v).base = emb x) →
    (∀ j, emb (mark j) = π (w j)) →
    (∀ j, Y j = a j * ((f j v).value.toMul : F)) →
    archAway π emb (ρ/N) x →
    (∀ j, archAway π emb (ρ/N) (x + mark j)) →
    ∀ j, ‖τ (Y j)‖ ≤ H*N ∧ ‖τ ((Y j)⁻¹)‖ ≤ H*N := by
  classical
  choose B hB bound using fun j =>
    SigmaExtension.markedArchTor S h g hg (w j) (z₀ j) (c j) (hw' j) M hM
  let cost (j : J) := max ‖s j‖ ‖(s j)⁻¹‖ * (B j / ρ)
  obtain ⟨H,hH⟩ := (Set.finite_range cost).bddAbove
  refine ⟨max 1 H,le_max_left _ _,?_⟩
  intro F Z A E _ _ _ _ τ D ι log law realize b f P emb mark x a Y N m v hn hm hv
    hw hz₀ hc hs hf he hY away plus j
  letI : Algebra F ℂ := τ.toAlgebra
  obtain ⟨z,hzM,hze⟩ := cover (emb x)
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have np : (0:ℝ) < N := zero_lt_one.trans_le n1
  have h₀ : ∀ p ∈ {t | S t = 0}, ρ / N ≤ ‖z-p‖ := by
    intro p ep
    exact away _ (by rw [map_sub,hz p ep,sub_zero,hze])
  have h₁ : ∀ p ∈ {t | S (t+w j) = 0}, ρ / N ≤ ‖z-p‖ := by
    intro p ep
    have e := hz (p+w j) ep
    rw [map_add] at e
    apply plus j
    rw [map_sub,hze,map_add,he,eq_neg_of_add_eq_zero_left e,sub_neg_eq_add]
  have bh := bound j D ι π log law realize exactness (b j) (hw j)
    (f j P) (hz₀ j) (hc j) N m hn hm
    (f j v) z (by rw [← map_nsmul,hv,map_nsmul]) ((hf j).trans hze.symm) hzM
    (ρ/N) (div_pos hρ np) ((div_le_one np).mpr (hρ'.trans n1)) h₀ h₁
  have aux {u t : ℂ} (hu : ‖u‖ ≤ max ‖s j‖ ‖(s j)⁻¹‖) (ht : ‖t‖ ≤ B j / (ρ/N)) :
      ‖u*t‖ ≤ max 1 H * N := by
    rw [norm_mul]
    refine (mul_le_mul hu ht (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _))).trans ?_
    rw [div_div_eq_mul_div,← div_mul_eq_mul_div,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hH (Set.mem_range_self (f := cost) j)).trans
      (le_max_right _ _)) np.le
  rw [map_inv₀,hY,map_mul,hs,mul_inv]
  exact ⟨aux (le_max_left _ _) bh.1,aux (le_max_right _ _) bh.2⟩

#print axioms curveSampleArchTor
end Q484.JointCrystal
