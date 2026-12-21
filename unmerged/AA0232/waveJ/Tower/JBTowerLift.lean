import JATowerLattice

namespace Q484.HeightGrid
open scoped Classical

theorem towerFlatInfSep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AddSubgroup E) (δ : ℝ) (shortest : ∀ v ∈ L, v ≠ 0 → δ ≤ ‖v‖)
    (N : ℕ) (hN : 0 < N) (v : E) (hv : v ∉ L) (tors : N • v ∈ L) :
    δ / (N : ℝ) ≤ sInf (Set.range (fun w : L => ‖v - (w : E)‖)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨w, rfl⟩
  have hmem : (N : ℝ) • (v - (w : E)) ∈ L := by
    rw [Nat.cast_smul_eq_nsmul, smul_sub]
    exact L.sub_mem tors (L.nsmul_mem w.property N)
  have hne : (N : ℝ) • (v - (w : E)) ≠ 0 := by
    apply smul_ne_zero hn.ne'
    exact sub_ne_zero.mpr fun he => hv (he.symm ▸ w.property)
  have h := shortest _ hmem hne
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn] at h
  exact (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact h)

theorem towerFlatInfDeletedRows {B I D : Type} [Fintype B] [Fintype I]
    (E X : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [∀ b, PseudoMetricSpace (X b)] (lattice : ∀ b, AddSubgroup (E b))
    [∀ b, DiscreteTopology (lattice b)] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (proj : ∀ b, I → X b) (deleted : B → Finset D)
      (point : ∀ b, D → X b) (N : ℕ), 0 < N →
      (∀ b i j, i ≠ j → ∃ v : E b, v ∉ lattice b ∧ N • v ∈ lattice b ∧
        dist (proj b i) (proj b j) =
          sInf (Set.range (fun w : lattice b => ‖v - (w : E b)‖))) →
      (Finset.univ.biUnion (fun b => (deleted b).biUnion (fun x =>
        Finset.univ.filter (fun i => dist (proj b i) (point b x) < δ / (2 * (N : ℝ)))))).card ≤
        ∑ b, (deleted b).card := by
  obtain ⟨δ, hδ, hmin⟩ := towerArchCommonRadius E lattice
    (fun b => towerDiscreteLatticeOpen (lattice b))
  refine ⟨δ, hδ, ?_⟩
  intro proj deleted point N hN flat
  refine towerDeletedRows deleted (fun b x =>
    Finset.univ.filter (fun i => dist (proj b i) (point b x) < δ / (2 * (N : ℝ)))) ?_
  intro b x _
  apply towerArchOrbitRows (proj b) (point b x) δ (N : ℝ)
  intro i j hij
  obtain ⟨v, hv, tors, hd⟩ := flat b i j hij
  rw [hd]
  exact towerFlatInfSep (lattice b) δ (hmin b) N hN v hv tors

end Q484.HeightGrid
