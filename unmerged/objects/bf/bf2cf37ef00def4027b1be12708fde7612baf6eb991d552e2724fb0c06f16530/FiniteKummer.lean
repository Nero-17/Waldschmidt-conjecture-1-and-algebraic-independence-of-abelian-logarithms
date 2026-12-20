import Q484.HeightFull.OpenImage

set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section

private theorem combine_torsion {A : Type} [AddCommGroup A] {m n : ℕ}
    (h : m.Coprime n) (x y : A) (hx : m • x = 0) (hy : n • y = 0) :
    ∃ z : A, n • z = x ∧ m • z = y := by
  have hb : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one]
  refine ⟨m.gcdB n • x + m.gcdA n • y, ?_, ?_⟩
  · have e := congrArg (fun a : ℤ => a • x) hb
    simp only [add_smul, mul_comm (m : ℤ), mul_smul, natCast_zsmul, hx, smul_zero,
      zero_add, one_smul] at e
    rw [smul_add, smul_comm n (m.gcdA n), hy, smul_zero, add_zero]
    exact e
  · have e := congrArg (fun a : ℤ => a • y) hb
    simp only [add_smul, mul_comm (n : ℤ), mul_smul, natCast_zsmul, hy, smul_zero,
      add_zero, one_smul] at e
    rw [smul_add, smul_comm m (m.gcdB n), hx, smul_zero, zero_add]
    exact e

private theorem combine_levels {A I : Type} [AddCommGroup A] (x : adelicTate I A)
    (n : ℕ) (s : Finset Nat.Primes) (i : I) :
    ∃ z : A, (∏ l ∈ s, l.val ^ (n+1)) • z = 0 ∧
      ∀ l ∈ s, ∃ b : ℕ, (∏ r ∈ s, r.val ^ (n+1)) = b * l.val ^ (n+1) ∧
        b • z = x.val l n i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, smul_zero _, by simp⟩
  | @insert p s hp ih =>
    obtain ⟨y,hy,hys⟩ := ih
    have h : (p.val ^ (n+1)).Coprime (∏ r ∈ s, r.val ^ (n+1)) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro l hl
      exact (((Nat.coprime_primes p.property l.property).mpr
        (fun e => hp ((Subtype.ext e : p = l).symm ▸ hl))).pow_left _).pow_right _
    obtain ⟨z,hz,hz'⟩ := combine_torsion h _ _ (adelicTate_killed x p n i) hy
    rw [Finset.prod_insert hp]
    refine ⟨z, by rw [mul_smul,hz,adelicTate_killed], ?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact ⟨_, mul_comm _ _, hz⟩
    obtain ⟨b,hb,he⟩ := hys l hl
    exact ⟨b * p.val ^ (n+1), by rw [hb]; ring, by rw [mul_smul,hz',he]⟩

variable {K I : Type} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type) [Field L] [Algebra K L] [DecidableEq L] [DecidableEq K]
    (P : I → W.Point) (q : Nat.Primes → ℕ → I → Point (W.baseChange L))
    (hq : ∀ (l : Nat.Primes) i, l.val • q l 0 i = weierstrassBasePoint W L (P i))
    (step : ∀ (l : Nat.Primes) n i, l.val • q l (n+1) i = q l n i)

local notation "A" => Point (W.baseChange L)

def finiteKummerBound (C : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ Q : I → A, (∀ i, N • Q i = weierstrassBasePoint W L (P i)) →
    ∃ H : AddSubgroup (I → killedBy N A), 0 < H.index ∧ H.index ≤ C ∧
      ∀ t ∈ H, ∃ g : weierstrassKernel W L N, ∀ i,
        Point.map (W' := W) g.val.toAlgHom (Q i) - Q i = (t i).val

omit [DecidableEq K] in
private theorem descend_difference {N m b : ℕ} (hb : N = b * m)
    (g : weierstrassKernel W L N) (Q R : A) (h : N • Q = m • R) :
    Point.map (W' := W) g.val.toAlgHom R - R =
      b • (Point.map (W' := W) g.val.toAlgHom Q - Q) := by
  let := weierstrassAction W L
  have he : N • (b • Q - R) = 0 := by
    rw [smul_sub, smul_comm N b, h, ← mul_smul, ← hb, sub_self]
  have hf : g.val • (b • Q - R) = b • Q - R := g.property ⟨_,he⟩
  change Point.map (W' := W) g.val.toAlgHom (b • Q - R) = _ at hf
  rw [map_sub,map_nsmul] at hf
  rw [smul_sub]
  rw [← sub_add_cancel (b • Point.map (W' := W) g.val.toAlgHom Q)
    (Point.map (W' := W) g.val.toAlgHom R), hf]
  abel

variable {C : ℕ}


private theorem finite_collision (hq : ∀ (l : Nat.Primes) i, l.val • q l 0 i = weierstrassBasePoint W L (P i)) (step : ∀ (l : Nat.Primes) n i, l.val • q l (n+1) i = q l n i) (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : A => m • a)) (bound : finiteKummerBound W L P C) (x : Fin (C+1) → adelicTate I A) (s : Finset Nat.Primes) (n M : ℕ) (hM : 0 < M) :
    ∃ a b : Fin (C+1), a ≠ b ∧ ∃ g : L ≃ₐ[K] L, g ∈ weierstrassKernel W L M ∧
      ∀ l ∈ s, ∀ i, Point.map (W' := W) g.toAlgHom (q l n i) - q l n i =
        -(x a).val l n i + (x b).val l n i := by
  classical
  let D := ∏ l ∈ s, l.val ^ (n+1)
  have hD : 0 < D := Finset.prod_pos fun l _ => pow_pos l.property.pos _
  let N := M * D
  have hN : 0 < N := Nat.mul_pos hM hD
  choose Q hQ using fun i => div N hN (weierstrassBasePoint W L (P i))
  obtain ⟨H,hpos,hcard,realize⟩ := bound N hN Q hQ
  let : H.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr hpos.ne'
  let := Fintype.ofFinite ((I → killedBy N A) ⧸ H)
  choose z hz hz' using fun a i => combine_levels (x a) n s i
  choose t ht using fun a i => div M hM (z a i)
  dsimp only at ht
  let T : Fin (C+1) → I → killedBy N A := fun a i => ⟨t a i, by
    change (M * D) • t a i = 0
    rw [mul_comm,mul_smul,ht]
    exact hz a i⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a => (T a : (I → killedBy N A) ⧸ H)) (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card]
      exact Nat.lt_succ_of_le hcard)
  obtain ⟨g,hg⟩ := realize _ (QuotientAddGroup.eq.mp he)
  refine ⟨a,b,hab,g.val,?_,?_⟩
  · intro u
    have hu : M • u.val = 0 := u.property
    exact g.property ⟨u.val, by change (M*D) • u.val = 0; rw [mul_comm,mul_smul,hu,smul_zero]⟩
  intro l hl i
  obtain ⟨r,hr,ha⟩ := hz' a i l hl
  obtain ⟨v,hv,hb⟩ := hz' b i l hl
  have erv : r = v := Nat.eq_of_mul_eq_mul_right (pow_pos l.property.pos _) (hr.symm.trans hv)
  subst v
  have hNr : N = (r*M) * l.val ^ (n+1) := by dsimp [N,D]; rw [hr]; ring
  rw [descend_difference W L hNr g (Q i) _ ((hQ i).trans
    (weierstrass_division_tower_level W L P q hq step l n i).symm),hg]
  change (r*M) • (-t a i + t b i) = _
  rw [mul_smul,smul_add,smul_neg,ht,ht,smul_add,smul_neg,ha,hb]

variable [Algebra.IsAlgebraic K L] [IsGalois K L]

private theorem adelic_collision (hq : ∀ (l : Nat.Primes) i, l.val • q l 0 i = weierstrassBasePoint W L (P i)) (step : ∀ (l : Nat.Primes) n i, l.val • q l (n+1) i = q l n i) (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : A => m • a)) (bound : finiteKummerBound W L P C) (x : Fin (C+1) → adelicTate I A) :
    ∃ a b : Fin (C+1), a ≠ b ∧ -x a + x b ∈ (adelicKummerMap W L P q hq step).range := by
  classical
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  let := weierstrassAction W L
  letI : ContinuousSMul (L ≃ₐ[K] L) A := Q484.Signed.galoisPointContinuous W L
  let X := (L ≃ₐ[K] L) × Fin (C+1) × Fin (C+1)
  let D : Finset Nat.Primes × ℕ → Set X := fun s =>
    {u | u.2.1 ≠ u.2.2} ∩
    (⋂ m : ℕ, ⋂ _ : m ≤ s.2, ⋂ y : killedBy (m+1) A, {u | u.1 • y.val = y.val}) ∩
    (⋂ l ∈ s.1, ⋂ j : ℕ, ⋂ _ : j ≤ s.2, ⋂ i : I,
      {u | u.1 • q l j i - q l j i = -(x u.2.1).val l j i + (x u.2.2).val l j i})
  have closed : ∀ s, IsClosed (D s) := by
    intro s
    apply IsClosed.inter
    · apply IsClosed.inter
      · exact (isClosed_discrete {v : Fin (C+1) × Fin (C+1) | v.1 ≠ v.2}).preimage continuous_snd
      · exact isClosed_iInter fun m => isClosed_iInter fun h => isClosed_iInter fun y =>
          isClosed_eq (continuous_fst.smul continuous_const) continuous_const
    refine isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_eq
        ((continuous_fst.smul continuous_const).sub continuous_const) ?_
    exact (continuous_of_discreteTopology (f := fun v : Fin (C+1) × Fin (C+1) =>
      -(x v.1).val l j i + (x v.2).val l j i)).comp continuous_snd
  have mono : Antitone D := by
    intro s t h u hu
    simp only [D,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq] at hu ⊢
    exact ⟨⟨hu.1.1,fun m hm => hu.1.2 m (hm.trans h.2)⟩,
      fun l hl j hj => hu.2 l (h.1 hl) j (hj.trans h.2)⟩
  have ne : ∀ s, (D s).Nonempty := by
    rintro ⟨s,n⟩
    obtain ⟨a,b,hab,g,hg,he⟩ := finite_collision W L P q hq step div bound x s n
      (n+1).factorial (Nat.factorial_pos _)
    refine ⟨(g,a,b),?_⟩
    simp only [D,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    refine ⟨⟨hab,?_⟩,?_⟩
    · intro m hm y
      obtain ⟨d,hd⟩ := Nat.dvd_factorial (Nat.succ_pos m) (Nat.succ_le_succ hm)
      have hy : (m+1) • y.val = 0 := y.property
      exact hg ⟨y.val, by change (n+1).factorial • y.val = 0; rw [hd,mul_comm,mul_smul,hy,smul_zero]⟩
    intro l hl j hj i
    refine Nat.decreasingInduction (motive := fun k _ => g • q l k i - q l k i = -(x a).val l k i + (x b).val l k i) ?_ (he l hl i) hj
    · intro j _ ih
      change Point.map (W' := W) g.toAlgHom (q l (j+1) i) - _ = _ at ih
      have e := congrArg (fun a : A => l.val • a) ih
      simp only [smul_sub, ← map_nsmul, step, smul_add, smul_neg,
        ((x a).property l i).2, ((x b).property l i).2] at e
      exact e
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D
    (fun s t => ⟨s ⊔ t,mono le_sup_left,mono le_sup_right⟩) ne (fun s => (closed s).isCompact) closed
  simp only [D,Set.mem_iInter,Set.mem_inter_iff,Set.mem_ofPred_eq] at hu
  have hg : u.1 ∈ allTorsionKernel W L :=
    Subgroup.mem_iInf.mpr fun m => (hu (∅,m)).1.2 m le_rfl
  refine ⟨u.2.1,u.2.2,(hu (∅,0)).1.1,Additive.ofMul ⟨u.1,hg⟩,?_⟩
  apply Subtype.ext
  funext l j i
  exact (hu ({l},j)).2 l (Finset.mem_singleton_self _) j le_rfl i
theorem adelicKummer_index_of_finite (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : A => m • a)) (bound : finiteKummerBound W L P C) :
    0 < (adelicKummerMap W L P q hq step).range.index ∧
    (adelicKummerMap W L P q hq step).range.index ≤ C := by
  classical
  let H := (adelicKummerMap W L P q hq step).range
  let B := adelicTate I A ⧸ H
  have no : ¬ Nonempty (Fin (C+1) ↪ B) := by
    rintro ⟨e⟩
    choose t ht using fun a => QuotientAddGroup.mk_surjective (e a)
    obtain ⟨a,b,hab,h⟩ := adelic_collision W L P q hq step div bound t
    apply hab
    apply e.injective
    rw [← ht a, ← ht b]
    exact QuotientAddGroup.eq.mpr h
  haveI : Finite B := by
    by_contra! hi
    let : Infinite B := hi
    exact no ⟨⟨fun i => Infinite.natEmbedding B i.val, fun _ _ h =>
      Fin.ext ((Infinite.natEmbedding B).injective h)⟩⟩
  let := Fintype.ofFinite B
  change 0 < H.index ∧ H.index ≤ C
  rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  refine ⟨Fintype.card_pos, ?_⟩
  by_contra! hc
  exact no (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hc))

#print axioms adelicKummer_index_of_finite
end
end Q484.Height
