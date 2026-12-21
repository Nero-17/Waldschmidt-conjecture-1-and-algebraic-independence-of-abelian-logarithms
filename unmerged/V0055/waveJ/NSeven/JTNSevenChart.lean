import JPNSevenChart

namespace Q484.Curve

variable {F S L : Type} [Field F] [CommRing S] [IsDomain S] [Field L]
  [Algebra F S] [Algebra F L] {ι V : Type*} [AddCommGroup V] [Module L V]

theorem n7_hit_row_span (x : S →ₐ[F] L) (t : S)
    (ht : Transcendental F (x t)) (h : Algebra.trdeg F S ≤ 1)
    (a b : ι → S) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (row : ι → V) :
    Submodule.span L (Set.range fun i => (x (a i) / x (b i)) • row i) =
      Submodule.span L (Set.range row) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hn := n7_hit_trdeg_fraction x t ht h (a i) (b i) (ha i) (hb i)
    have hm : (x (a i) / x (b i)) • row i ∈
        Submodule.span L (Set.range fun j => (x (a j) / x (b j)) • row j) :=
      Submodule.subset_span ⟨i, rfl⟩
    change row i ∈ Submodule.span L (Set.range fun j => (x (a j) / x (b j)) • row j)
    simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using
      (Submodule.span L (Set.range fun j => (x (a j) / x (b j)) • row j)).smul_mem
        (x (a i) / x (b i))⁻¹ hm

theorem n7_hit_stacked_finrank (x : S →ₐ[F] L) (t : S)
    (ht : Transcendental F (x t)) (h : Algebra.trdeg F S ≤ 1)
    (a b : ι → S) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    {κ : Type*} (M : Matrix ι κ L) :
    Module.finrank L (Submodule.span L
      (Set.range fun i j => (x (a i) / x (b i)) * M i j)) =
    Module.finrank L (Submodule.span L (Set.range fun i => M i)) := by
  change Module.finrank L (Submodule.span L
    (Set.range fun i => (x (a i) / x (b i)) • M i)) = _
  rw [n7_hit_row_span x t ht h a b ha hb (fun i => M i)]

end Q484.Curve
