import JActualTower1752Blocks
namespace Q484.Curve
open Module

theorem tower1802Isogeny {L E G P : Type*} [Field L] [CharZero L]
    [AddCommGroup E] [Module L E] [AddCommGroup G] [AddCommGroup P]
    (H : AddSubgroup G) (logMap : G →+ E) (embed : P →+ H)
    [Finite (H ⧸ embed.range)] :
    Submodule.span L (Set.range fun u => logMap (embed u).val) =
      Submodule.span L (logMap '' (H : Set G)) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨u,rfl⟩
    exact ⟨_,(embed u).property,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  let n := Nat.card (H ⧸ embed.range)
  have hn : (n : L) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := H ⧸ embed.range)).ne'
  have hm : n • (⟨y,hy⟩ : H) ∈ embed.range := by
    rw [← QuotientAddGroup.ker_mk' embed.range]
    apply AddMonoidHom.mem_ker.mpr
    change QuotientAddGroup.mk' embed.range (n • (⟨y,hy⟩ : H)) = 0
    rw [map_nsmul]
    exact card_nsmul_eq_zero'
  obtain ⟨u,hu⟩ := hm
  have h : logMap (embed u).val ∈
      Submodule.span L (Set.range fun w => logMap (embed w).val) :=
    Submodule.subset_span ⟨u,rfl⟩
  rw [hu] at h
  change logMap (n • y) ∈ _ at h
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul L] at h
  have back := (Submodule.span L (Set.range fun w => logMap (embed w).val)).smul_mem (n : L)⁻¹ h
  rw [inv_smul_smul₀ hn] at back
  exact back

#print axioms tower1802Isogeny
end Q484.Curve
