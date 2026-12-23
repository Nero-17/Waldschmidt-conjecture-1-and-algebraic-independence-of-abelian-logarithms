import JActualTower1802Isogeny
import JActualTower1752Dual
namespace Q484.Curve

theorem tower1814Forward {L E G : Type*} [Field L] [CharZero L]
    [AddCommGroup E] [Module L E] [AddCommGroup G]
    (H : AddSubgroup G) (logMap : G →+ E)
    {J : Type*} (B : J → Type*) (r a : J → ℕ)
    (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (D : J → Type*) [∀ j, AddCommGroup (D j)]
    (embed : (∀ i : Σ j, B j, D i.1) →+ H) [Finite (H ⧸ embed.range)]
    (factorLog : ∀ j, D j →+ (Fin (a j) → L))
    (factorBasis : ∀ j, Fin (r j) → D j)
    (rows : ∀ j k, factorLog j (factorBasis j k) = M j k)
    (split : ∀ u j b, R j b (logMap (embed u).val) = factorLog j (u ⟨j,b⟩))
    (generate : ∀ j (y : D j), ∃ n : ℕ, 0 < n ∧ ∃ z : Fin (r j) → ℤ,
      n • y = ∑ k, z k • factorBasis j k) :
    ∀ y ∈ H, ∀ j b, R j b (logMap y) ∈ Submodule.span L (Set.range fun k => M j k) := by
  intro y hy j b
  let P := Submodule.span L (Set.range fun k => M j k)
  have h : Submodule.span L (logMap '' (H : Set G)) ≤ P.comap (R j b) := by
    rw [← tower1802Isogeny H logMap embed]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    change R j b (logMap (embed u).val) ∈ P
    rw [split]
    obtain ⟨n,hn,z,hz⟩ := generate j (u ⟨j,b⟩)
    have hn' : (n : L) ≠ 0 := by exact_mod_cast hn.ne'
    have hm : (n : L) • factorLog j (u ⟨j,b⟩) ∈ P := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hz, map_sum]
      apply Submodule.sum_mem
      intro k _
      rw [map_zsmul, rows]
      exact P.toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨k,rfl⟩) _
    have back := P.smul_mem (n : L)⁻¹ hm
    rw [inv_smul_smul₀ hn'] at back
    exact back
  exact h (Submodule.subset_span ⟨y,hy,rfl⟩)

#print axioms tower1814Forward
end Q484.Curve
