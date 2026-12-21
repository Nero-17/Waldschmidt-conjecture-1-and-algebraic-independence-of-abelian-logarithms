import JSNSevenFraction

namespace Q484.Curve

variable {ι κ : Type}

def n7_minor_orders {K : Type} [Field K] (A : Matrix ι κ K) : Set ℕ :=
  {n | ∃ (r : Fin n ↪ ι) (c : Fin n ↪ κ), (A.submatrix r c).det ≠ 0}

variable {F S L : Type} [Field F] [CommRing S] [IsDomain S]
  [Field L] [Algebra F S] [Algebra F L]
  (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
  (h : Algebra.trdeg F S ≤ 1) (A : Matrix ι κ (FractionRing S))

theorem n7_hit_fraction_minor_orders :
    n7_minor_orders (A.map (n7_hit_fraction x t ht h)) = n7_minor_orders A := by
  ext n
  constructor
  · rintro ⟨r, c, hn⟩
    exact ⟨r, c, (n7_hit_fraction_minor_det_ne_zero_iff x t ht h A r c).mp hn⟩
  · rintro ⟨r, c, hn⟩
    exact ⟨r, c, (n7_hit_fraction_minor_det_ne_zero_iff x t ht h A r c).mpr hn⟩

theorem n7_hit_fraction_max_minor_order [Fintype ι] :
    sSup (n7_minor_orders (A.map (n7_hit_fraction x t ht h))) =
      sSup (n7_minor_orders A) := by
  rw [n7_hit_fraction_minor_orders x t ht h A]

theorem n7_minor_order_isGreatest {K : Type} [Field K] [Fintype ι]
    (B : Matrix ι κ K) :
    IsGreatest (n7_minor_orders B) (sSup (n7_minor_orders B)) := by
  have hb : BddAbove (n7_minor_orders B) := by
    refine ⟨Fintype.card ι, ?_⟩
    rintro n ⟨r, c, _⟩
    simpa using Fintype.card_le_of_injective r r.injective
  have hn : (n7_minor_orders B).Nonempty := by
    refine ⟨0, ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩,
      ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩, ?_⟩
    simp
  exact ⟨Nat.sSup_mem hn hb, fun _ hm => le_csSup hb hm⟩

theorem n7_hit_fraction_max_minor_witness [Fintype ι] :
    IsGreatest (n7_minor_orders (A.map (n7_hit_fraction x t ht h)))
      (sSup (n7_minor_orders A)) := by
  rw [n7_hit_fraction_minor_orders x t ht h A]
  exact n7_minor_order_isGreatest A

end Q484.Curve
