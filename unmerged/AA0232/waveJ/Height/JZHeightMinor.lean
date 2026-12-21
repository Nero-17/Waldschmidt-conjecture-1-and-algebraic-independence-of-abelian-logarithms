import JLHeightRing

namespace Q484.Height.SegreChart
open MvPolynomial
noncomputable section
variable {I J : Type} (K : Type) [Field K] (a : I) (b : J)
  [DecidableEq I] [DecidableEq J]

def jzEntry (i : I) (j : J) : MvPolynomial {ij : I × J // ij ≠ (a,b)} K :=
  if h : (i,j) = (a,b) then 1 else X ⟨(i,j),h⟩

theorem jzMap_entry (i : I) (j : J) :
    chartMap K a b (jzEntry K a b i j) =
      (if hi : i = a then 1 else X (Sum.inl ⟨i,hi⟩)) *
      (if hj : j = b then 1 else X (Sum.inr ⟨j,hj⟩)) := by
  by_cases h : (i,j) = (a,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [jzEntry]
  · rw [jzEntry, dif_neg h]
    simp only [chartMap, aeval_X]

def jzPivotIdeal : Ideal (MvPolynomial {ij : I × J // ij ≠ (a,b)} K) :=
  Ideal.span (Set.range fun ij : I × J =>
    jzEntry K a b ij.1 ij.2 - jzEntry K a b ij.1 b * jzEntry K a b a ij.2)

def jzMinorIdeal : Ideal (MvPolynomial {ij : I × J // ij ≠ (a,b)} K) :=
  Ideal.span (Set.range fun t : (I × J) × (I × J) =>
    jzEntry K a b t.1.1 t.1.2 * jzEntry K a b t.2.1 t.2.2 -
    jzEntry K a b t.1.1 t.2.2 * jzEntry K a b t.2.1 t.1.2)

theorem jzPivot_le_minor : jzPivotIdeal K a b ≤ jzMinorIdeal K a b := by
  unfold jzPivotIdeal jzMinorIdeal
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  apply Ideal.subset_span
  refine ⟨((i,j),(a,b)), ?_⟩
  simp only [show jzEntry K a b a b = 1 by simp [jzEntry], mul_one]

theorem jzMinor_le_ker :
    jzMinorIdeal K a b ≤ RingHom.ker (chartMap K a b).toRingHom := by
  unfold jzMinorIdeal
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,rfl⟩
  rw [RingHom.mem_ker]
  change chartMap K a b (jzEntry K a b i j * jzEntry K a b k l -
    jzEntry K a b i l * jzEntry K a b k j) = 0
  simp only [map_sub, map_mul, jzMap_entry]
  ring

theorem jzKer_le_pivot :
    RingHom.ker (chartMap K a b).toRingHom ≤ jzPivotIdeal K a b := by
  let q := Ideal.Quotient.mkₐ K (jzPivotIdeal K a b)
  let liftVar : ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) →
      (MvPolynomial {ij : I × J // ij ≠ (a,b)} K ⧸ jzPivotIdeal K a b)
    | .inl i => q (jzEntry K a b i.val b)
    | .inr j => q (jzEntry K a b a j.val)
  have hab : jzEntry K a b a b = 1 := by simp [jzEntry]
  have hs : (aeval liftVar).comp (chartMap K a b) = q := by
    ext ij
    obtain ⟨⟨i,j⟩,hne⟩ := ij
    have h : q (jzEntry K a b i j) =
        q (jzEntry K a b i b * jzEntry K a b a j) := by
      apply Ideal.Quotient.eq.mpr
      unfold jzPivotIdeal
      exact Ideal.subset_span ⟨(i,j),rfl⟩
    have he : X (R := K) (⟨(i,j),hne⟩ : {ij : I × J // ij ≠ (a,b)}) =
        jzEntry K a b i j := by rw [jzEntry, dif_neg hne]
    rw [he, AlgHom.comp_apply, jzMap_entry, h, map_mul, map_mul]
    by_cases hi : i = a <;> by_cases hj : j = b <;>
      simp [liftVar, hi, hj, hab]
  intro p hp
  have hz : chartMap K a b p = 0 := RingHom.mem_ker.mp hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [← hs, AlgHom.comp_apply, hz, map_zero]

theorem jzPivot_eq_ker :
    jzPivotIdeal K a b = RingHom.ker (chartMap K a b).toRingHom :=
  le_antisymm ((jzPivot_le_minor K a b).trans (jzMinor_le_ker K a b))
    (jzKer_le_pivot K a b)

theorem jzMinor_eq_pivot : jzMinorIdeal K a b = jzPivotIdeal K a b :=
  le_antisymm ((jzMinor_le_ker K a b).trans (jzKer_le_pivot K a b))
    (jzPivot_le_minor K a b)

theorem jzMinor_prime : (jzMinorIdeal K a b).IsPrime := by
  rw [jzMinor_eq_pivot, jzPivot_eq_ker]
  exact RingHom.ker_isPrime _

end
end Q484.Height.SegreChart
