import Q484.HeightFull.OpenImage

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
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint W L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)

local notation "A" => Point (W.baseChange L)

def finiteKummerBound (C : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ Q : I → A, (∀ i, N • Q i = weierstrassBasePoint W L (P i)) →
    ∃ H : AddSubgroup (I → killedBy N A), 0 < H.index ∧ H.index ≤ C ∧
      ∀ t ∈ H, ∃ g : weierstrassKernel W L N, ∀ i,
        Point.map (W' := W) g.val.toAlgHom (Q i) - Q i = (t i).val

private theorem descend_difference {N m b : ℕ} (hb : N = b * m)
    (g : weierstrassKernel W L N) (Q R : A) (h : N • Q = m • R) :
    Point.map (W' := W) g.val.toAlgHom R - R =
      b • (Point.map (W' := W) g.val.toAlgHom Q - Q) := by
  letI := weierstrassAction W L
  have he : N • (b • Q - R) = 0 := by
    rw [smul_sub, smul_comm N b, h, ← mul_smul, ← hb, sub_self]
  have hf : g.val • (b • Q - R) = b • Q - R := g.property ⟨_,he⟩
  change Point.map (W' := W) g.val.toAlgHom (b • Q - R) = _ at hf
  rw [map_sub,map_nsmul] at hf
  rw [smul_sub]
  rw [← sub_add_cancel (b • Point.map (W' := W) g.val.toAlgHom Q)
    (Point.map (W' := W) g.val.toAlgHom R), hf]
  abel

variable (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : A => m • a))
  {C : ℕ} (bound : finiteKummerBound W L P C)
  (x : Fin (C+1) → adelicTate I A)

include hq step div bound in
private theorem finite_collision (s : Finset Nat.Primes) (n M : ℕ) (hM : 0 < M) :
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
  letI : H.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr hpos.ne'
  letI := Fintype.ofFinite ((I → killedBy N A) ⧸ H)
  choose z hz hz' using fun a i => combine_levels (x a) n s i
  choose t ht using fun a i => div M hM (z a i)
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
end
end Q484.Height
