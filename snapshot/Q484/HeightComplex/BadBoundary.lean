import Q484.FourierCut.SiteGeometry
import Q484.FourierCut.FamilyMap

namespace Q484.Height
open Q484.Arch Q484.FourierCut

private theorem hp_site_faces (d N D : ℕ) (hn : 0 < N) :
    (siteFaces d N D).card * N ≤ 2*D*d*Fintype.card (Fin d → Fin N) := by
  classical
  let s := axisEdges N N D
  let t := fun i : Fin d => Finset.univ.filter (fun x : Fin d → Fin N => x i ∈ s)
  have he : siteFaces d N D ⊆ Finset.univ.biUnion t := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi⟩ := (mem_boxBad Unit d _).mp hy
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hs : s.card ≤ 2*D := by
    simpa only [Nat.div_self hn, one_mul] using axisEdges_card hn le_rfl D
  have count (i : Fin d) : (t i).card*N ≤ 2*D*Fintype.card (Fin d → Fin N) := by
    let f : (↥(t i) × Fin N) → (↥s × (Fin d → Fin N)) := fun p =>
      (⟨p.1.val i, (Finset.mem_filter.mp p.1.property).2⟩, Function.update p.1.val i p.2)
    let g : (↥s × (Fin d → Fin N)) → ((Fin d → Fin N) × Fin N) := fun p =>
      (Function.update p.2 i p.1.val, p.2 i)
    have undo (p : ↥(t i) × Fin N) : g (f p) = (p.1.val,p.2) := by simp [g,f]
    have hf : Function.Injective f := by
      intro p q h
      have h' := congrArg g h
      rw [undo, undo] at h'
      have hfst := congrArg Prod.fst h'
      have hsnd := congrArg Prod.snd h'
      exact Prod.ext (Subtype.ext hfst) hsnd
    refine le_trans ?_ (Nat.mul_le_mul_right _ hs)
    simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
      Fintype.card_le_of_injective f hf
  calc
    _ ≤ (∑ i : Fin d, (t i).card) * N :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card he).trans Finset.card_biUnion_le)
    _ = ∑ i : Fin d, (t i).card*N := Finset.sum_mul _ _ _
    _ ≤ ∑ _i : Fin d, 2*D*Fintype.card (Fin d → Fin N) :=
      Finset.sum_le_sum fun i _ => count i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul]; ring

abbrev HpGrid (d N : ℕ) := Multiplicative (Fin d → ZMod N)

theorem bad_grid_boundary (d N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 < ε)
    (mesh : (N : ℝ)⁻¹ ≤ ε) :
    ∃ s : Finset (HpGrid d N), (s.card : ℝ) ≤ 18*d*ε*Fintype.card (HpGrid d N) ∧
      ∀ x ∉ s, ∀ i, 8*ε ≤ ((x.toAdd i).val : ℝ)/N ∧
        ((x.toAdd i).val : ℝ)/N ≤ 1-8*ε := by
  classical
  let D := ⌈8*ε*N⌉₊
  have hn := NeZero.pos N
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hlo : 8*ε*N ≤ D := Nat.le_ceil _
  have hhi : (D : ℝ) ≤ 9*ε*N := by
    have h := mul_le_mul_of_nonneg_right mesh hn'.le
    rw [inv_mul_cancel₀ hn'.ne'] at h
    have h' : (D : ℝ) < 8*ε*N + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  let e : HpGrid d N ≃ (Fin d → Fin N) :=
    (show HpGrid d N ≃ (Fin d → ZMod N) from
      ⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ => rfl, fun _ => rfl⟩).trans
      (torsionEquiv d N)
  refine ⟨(siteFaces d N D).map e.symm.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map, Fintype.card_congr e]
    apply le_of_mul_le_mul_right _ hn'
    calc
      _ ≤ 2*(D : ℝ)*d*(Fintype.card (Fin d → Fin N) : ℝ) := by
        exact_mod_cast hp_site_faces d N D hn
      _ ≤ 2*(9*ε*N)*d*(Fintype.card (Fin d → Fin N) : ℝ) := by gcongr
      _ = _ := by ring
  · intro x hx i
    have h : e x ∉ siteFaces d N D :=
      fun he => hx (Finset.mem_map.mpr ⟨e x, he, e.symm_apply_apply x⟩)
    have hall := siteFaces_inside (δ := 8*ε) (η := 0) hn (by simpa using hlo) h i
    simp only [mul_zero, add_zero] at hall
    exact hall

end Q484.Height
