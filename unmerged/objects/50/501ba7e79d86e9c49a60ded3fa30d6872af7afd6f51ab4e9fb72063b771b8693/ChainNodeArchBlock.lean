import Q484.HeightFull.MarkedArchGrid
import Q484.SingleCrystal.ChainSource
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Finset
open scoped Classical
set_option maxHeartbeats 2300000

theorem chainNodeArchBlock {T J : Type} [AddCommGroup T] [Fintype J]
    (π : ℂ →+ T) (Λ : ℤ × ℤ →+ ℂ) (onto : Function.Surjective π)
    (hinj : Function.Injective Λ) (exactness : ∀ w, π w = 0 ↔ ∃ a, Λ a = w)
    (ω₁ ω₂ : ℂ) (period_eq : ∀ k, Λ k = k.1 * ω₁ + k.2 * ω₂)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * ω₁ + b * ω₂) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ {B : Type} [AddCommGroup B] {N : ℕ} [NeZero N]
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (emb : B →+ T) (_ : Function.Injective emb)
    (D : J → B) (x : B) (e : (Fin 2 → ZMod N) ≃ (ZMod N × ZMod N)),
    ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ Fintype.card (Option (Bool × J)) ∧
      ∀ a ∉ bad, let y := x + (β.symm (e a)).val
        archAway π emb (ρ/N) y ∧ ∀ j,
          archAway π emb (ρ/N) (y + D j) ∧ archAway π emb (ρ/N) (y - D j) := by
  obtain ⟨u,v,C,hu,hu',hv,hv',hC,cu,cv⟩ := period_dual_of_span ω₁ ω₂ span
  let ρ : ℝ := 1 / (16*C+1)
  have hr : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hr,by unfold ρ; exact div_le_self zero_le_one (by linarith),?_⟩
  intro B _ N _ β emb hemb D x e
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs : 16*C*(ρ/N)*N ≤ 1 := by
    rw [mul_assoc,div_mul_cancel₀ _ hn.ne']
    unfold ρ
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨p,hp⟩ := markedArchPermBase β π emb hemb Λ onto hinj exactness ω₁ ω₂ period_eq
  obtain ⟨s,hsx⟩ := onto (emb x)
  choose q hq using fun j => onto (emb (D j))
  let pole : Option (Bool × J) → ℂ := fun j => match j with
    | none => 0
    | some (b,k) => if b then q k else -q k
  choose t ht hm using fun j => bad_lattice_disc (N:=N) s (pole j) ω₁ ω₂ u v hu hu' hv hv' cu cv hs
  refine ⟨(univ.biUnion t).map (e.trans p).symm.toEmbedding,?_,?_⟩
  · rw [card_map]
    exact card_biUnion_le.trans ((sum_le_sum (fun j _ => ht j)).trans (by simp))
  intro a ha y
  let z := p (e a)
  let r := s + ((z.1.val:ℝ)/N) • ω₁ + ((z.2.val:ℝ)/N) • ω₂
  have hrep : π r = emb y := by
    unfold r y
    rw [add_assoc,map_add,hsx,map_add emb]
    exact congrArg (emb x + ·) (hp (e a))
  have avoid (j : Option (Bool × J)) (b : B) (hb : emb b + π (pole j) = emb y) :
      archAway π emb (ρ/N) b := by
    intro w hw
    obtain ⟨k,hk⟩ := (exactness (r-(w+pole j))).mp (by rw [map_sub,hrep,map_add π w,hw,hb,sub_self])
    have hk' : r-(w+pole j) = (k.1:ℝ) • ω₁ + (k.2:ℝ) • ω₂ := by
      rw [← hk]; simp [period_eq,Complex.real_smul]
    apply le_of_not_gt
    intro hw'
    apply ha
    refine mem_map.mpr ⟨z,mem_biUnion.mpr ⟨j,mem_univ _,hm j z k.1 k.2 ?_⟩,
      (e.trans p).symm_apply_apply a⟩
    change dist r _ < _
    rw [add_assoc,← hk',dist_eq_norm,show r - (pole j + (r - (w + pole j))) = w by abel]
    linarith [norm_nonneg w]
  exact ⟨avoid none y (by simp [pole]), fun j =>
    ⟨avoid (some (false,j)) (y+D j) (by simp [pole,hq]),
     avoid (some (true,j)) (y-D j) (by simp [pole,hq])⟩⟩
#print axioms chainNodeArchBlock
end Q484.JointCrystal



