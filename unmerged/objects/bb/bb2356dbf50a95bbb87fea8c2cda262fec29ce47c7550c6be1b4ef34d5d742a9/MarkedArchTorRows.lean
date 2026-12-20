import Q484.HeightFull.MarkedArchTor
import Q484.HeightFull.MarkedArchAvoid
import Q484.HeightComplex.PoleOrbit
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {I T : Type} [AddCommGroup T] {K : I → Type}
  [LinearOrder I] [Fintype I] [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))

theorem markedArchTorRows (projC : ℂ →+ T) (M : Set ℂ) (hM : IsCompact M)
    (cover : ∀ t, ∃ z ∈ M, projC z = t) (S : ℂ → ℂ) {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi) (hz : ∀ z, S z = 0 → projC z = 0)
    (exactness : ∀ w, projC w = 0 ↔ ∃ a, Λ a = w)
    (g : ℂ →ₗ[ℝ] ℂ) (hg : ∀ v, g (Λ v) = quasi v)
    (w z₀ c s : ∀ i, Labels K i → ℂ) (hw' : ∀ i j, S (w i j) ≠ 0)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (F : Type) [Field F] [Algebra F ℂ]
    {N d : ℕ} [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
      {Z E A : Type} [AddCommGroup Z] [AddCommGroup E] [AddCommGroup A] (Q : Z)
      (basis : killedBy N Z ≃+ TorsionCoords I N)
      (β : killedBy N E ≃+ ZMod N × ZMod N)
      (base : Z →+ (I → E)) (mark : ∀ i, K i → E) (emb : E →+ T)
      (D : SigmaExtension A F) (ι : A →+ T) (log : A → ℂ)
      (_law : ∀ a, projC (log a) = ι a)
      (_realize : ∀ a b d, algebraMap F ℂ ((D.μ a b d).toMul : F) =
        sigmaMultiply S (log a) (log b) (log d))
      (b : ∀ i, Labels K i → A) (f : ∀ i j, Z →+ D.Point (b i j))
      (a : ∀ i, Labels K i → F) (Y : (Fin d → ZMod N) → ∀ i, Labels K i → F),
      (∀ i j, ι (b i j) = projC (w i j)) →
      (∀ i j, ι (f i j (N • Q)).base = projC (z₀ i j)) →
      (∀ i j, algebraMap F ℂ ((f i j (N • Q)).value.toMul : F) = c i j) →
      (∀ i j, algebraMap F ℂ (a i j) = s i j) →
      (∀ (i : I) (j : K i) v, ι (f (.inl i) j v).base = emb (base v i)) →
      (∀ i j, emb (marks mark i j) = projC (w i j)) →
      (∀ y : Fin d → ZMod N,
        let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
        Good (combined (base row.2.1) row.2.2) (marks mark) →
        ∀ i j, Y y i j = a i j * ((f i j row.2.1).value.toMul : F)) →
      ∀ y : Fin d → ZMod N,
        let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
        let P := combined (base row.2.1) row.2.2
        Good P (marks mark) →
        (∀ i, archAway projC emb (ρ/N) (P i) ∧ ∀ j,
          archAway projC emb (ρ/N) (P i + marks mark i j) ∧
          archAway projC emb (ρ/N) (P i - marks mark i j)) →
        ∀ i j, ‖algebraMap F ℂ (Y y i j)‖ ≤ H*N ∧ ‖algebraMap F ℂ ((Y y i j)⁻¹)‖ ≤ H*N := by
  classical
  choose B hB bound using fun i j =>
    SigmaExtension.markedArchTor S h g hg (w i j) (z₀ i j) (c i j) (hw' i j) M hM
  let cost (p : Σ i, Labels K i) := max ‖s p.1 p.2‖ ‖(s p.1 p.2)⁻¹‖ * (B p.1 p.2 / ρ)
  obtain ⟨H,hH⟩ := (Set.finite_range cost).bddAbove
  refine ⟨max 1 H,le_max_left _ _,?_⟩
  intro F _ _ N d _ idx Z E A _ _ _ Q basis β base mark emb D ι log law realize b f a Y
    hw hz₀ hc hs hf hm hY y row P good away i j
  cases i with
  | inr _ => exact Empty.elim j
  | inl i =>
    let k : Idx := .inl i
    obtain ⟨z,hzM,hze⟩ := cover (emb (P k))
    have n1 : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    have np : (0:ℝ) < N := zero_lt_one.trans_le n1
    have hp : N • row.2.1 = row.1.val • (N • Q) := by
      let t := y ∘ idx.symm
      let m := (columnSplit I N t).1
      change N • (m.1.val • Q + (basis.symm m.2).val) = m.1.val • (N • Q)
      rw [smul_add,(basis.symm m.2).property,add_zero,smul_comm]
    have hz' : ι (f k j row.2.1).base = projC z := (hf i j _).trans hze.symm
    have h₀ : ∀ p ∈ {t | S t = 0}, ρ / N ≤ ‖z-p‖ := by
      intro p ep
      exact (away k).1 _ (by rw [map_sub,hz p ep,sub_zero,hze])
    have h₁ : ∀ p ∈ {t | S (t+w k j) = 0}, ρ / N ≤ ‖z-p‖ := by
      intro p ep
      have e := hz (p+w k j) ep
      rw [map_add] at e
      apply ((away k).2 j).1
      rw [map_sub,hze,map_add,hm,eq_neg_of_add_eq_zero_left e,sub_neg_eq_add]
    have bh := bound k j D ι projC log law realize exactness (b k j) (hw k j)
      (f k j (N • Q)) (hz₀ k j) (hc k j) N row.1.val (NeZero.pos _) (ZMod.val_lt _).le
      (f k j row.2.1) z (by rw [← map_nsmul,hp,map_nsmul]) hz' hzM (ρ/N) (div_pos hρ np)
      ((div_le_one np).mpr (hρ'.trans n1)) h₀ h₁
    have aux {u v : ℂ} (hu : ‖u‖ ≤ max ‖s k j‖ ‖(s k j)⁻¹‖) (hv : ‖v‖ ≤ B k j / (ρ/N)) :
        ‖u*v‖ ≤ max 1 H * N := by
      rw [norm_mul]
      refine (mul_le_mul hu hv (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _))).trans ?_
      rw [div_div_eq_mul_div,← div_mul_eq_mul_div,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hH (Set.mem_range_self (f := cost) ⟨k,j⟩)).trans
        (le_max_right _ _)) np.le
    rw [map_inv₀,hY y good,map_mul,hs,mul_inv]
    exact ⟨aux (le_max_left _ _) bh.1,aux (le_max_right _ _) bh.2⟩

#print axioms markedArchTorRows
end Q484.HeightFull
