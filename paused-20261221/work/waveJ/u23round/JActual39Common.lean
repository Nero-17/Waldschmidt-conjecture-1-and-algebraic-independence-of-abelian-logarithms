import JActual39Generators
namespace Q484.Rank

theorem actual39_common {s n m : ℕ} (M : Fin s → Matrix (Fin n) (Fin m) ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ Z : Fin s → Matrix (Fin n) (Fin m) ℤ,
      ∀ i u v, (Z i u v : ℚ) / (D : ℚ) = M i u v := by
  let D := ∏ i : Fin s, ∏ u : Fin n, ∏ v : Fin m, (M i u v).den
  have hD : 0 < D := Finset.prod_pos fun i _ =>
    Finset.prod_pos fun u _ => Finset.prod_pos fun v _ => (M i u v).den_pos
  have hd : ∀ i u v, (M i u v).den ∣ D := by
    intro i u v
    have hv : (M i u v).den ∣ ∏ w : Fin m, (M i u w).den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    have hu : (∏ w : Fin m, (M i u w).den) ∣
        ∏ y : Fin n, ∏ w : Fin m, (M i y w).den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ u)
    have hi : (∏ y : Fin n, ∏ w : Fin m, (M i y w).den) ∣ D :=
      Finset.dvd_prod_of_mem (fun j => ∏ y : Fin n, ∏ w : Fin m, (M j y w).den)
        (Finset.mem_univ i)
    exact hv.trans (hu.trans hi)
  have hex : ∀ i u v, ∃ r : ℕ, D = (M i u v).den * r := hd
  choose r hr using hex
  refine ⟨D,hD,fun i => Matrix.of fun u v => (M i u v).num * (r i u v : ℤ),?_⟩
  intro i u v
  change (((M i u v).num * (r i u v : ℤ) : ℤ) : ℚ) / (D : ℚ) = M i u v
  have hn : ((M i u v).den : ℚ) ≠ 0 := by exact_mod_cast (M i u v).den_pos.ne'
  have hp : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  apply (div_eq_iff hp).mpr
  rw [Int.cast_mul, Int.cast_natCast, (div_eq_iff hn).mp (Rat.num_div_den (M i u v)),
    mul_assoc, ← Nat.cast_mul, ← hr i u v]

theorem actual39_common_span {s n m : ℕ} (M : Fin s → Matrix (Fin n) (Fin m) ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ Z : Fin s → Matrix (Fin n) (Fin m) ℤ,
      Q484.Main.actual39_decode_matrix (fun i u v => (Z i u v,D)) = M ∧
      Submodule.span ℚ (Set.range (fun i (z : Fin n × Fin m) => (Z i z.1 z.2 : ℚ))) =
        Submodule.span ℚ (Set.range (fun i (z : Fin n × Fin m) => M i z.1 z.2)) := by
  obtain ⟨D,hD,Z,hZ⟩ := actual39_common M
  refine ⟨D,hD,Z,?_,?_⟩
  · funext i
    ext u v
    exact hZ i u v
  have hp : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : (fun z : Fin n × Fin m => (Z i z.1 z.2 : ℚ)) =
        (D : ℚ) • (fun z : Fin n × Fin m => M i z.1 z.2) := by
      funext z
      exact ((div_eq_iff hp).mp (hZ i z.1 z.2)).trans (mul_comm _ _)
    change (fun z : Fin n × Fin m => (Z i z.1 z.2 : ℚ)) ∈
      Submodule.span ℚ (Set.range (fun j (z : Fin n × Fin m) => M j z.1 z.2))
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : (fun z : Fin n × Fin m => M i z.1 z.2) =
        (D : ℚ)⁻¹ • (fun z : Fin n × Fin m => (Z i z.1 z.2 : ℚ)) := by
      funext z
      change M i z.1 z.2 = (D : ℚ)⁻¹ * (Z i z.1 z.2 : ℚ)
      rw [← hZ i z.1 z.2, div_eq_mul_inv, mul_comm]
    change (fun z : Fin n × Fin m => M i z.1 z.2) ∈
      Submodule.span ℚ (Set.range (fun j (z : Fin n × Fin m) => (Z j z.1 z.2 : ℚ)))
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
end Q484.Rank
