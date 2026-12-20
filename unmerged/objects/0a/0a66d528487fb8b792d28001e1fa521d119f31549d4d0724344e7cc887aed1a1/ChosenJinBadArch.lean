import Q484.SingleCrystal.ChainSampleArchX
import Q484.SingleCrystal.ChainNodeArchGridsSource
import Q484.JointCrystal.CurveBoxChartPoints
import Q484.JointCrystal.ManyNodeSampleDiagonal
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.JointCrystal Q484.Local Finset NumberField
open Q484.Geometry Q484.AddSection Q484.AddGraph
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
noncomputable section
variable {N : ℕ} [NeZero N] {F : Type} [Field F] [NumberField F]

def chosenJinBadVec {B : Type} [AddCommGroup B] (β : killedBy N B ≃+ ZMod N × ZMod N)
    (X : B → F) (v : InfinitePlace F) (C : ℝ) (x : B) :
    Finset (Fin 2 → ZMod N) :=
  univ.filter fun a => ¬ (x + curveBoxTorsion β a ≠ 0 ∧
    ‖v.embedding (X (x + curveBoxTorsion β a))‖ ≤ C*N^2)

def chosenJinPair : (Fin 2 → ZMod N) ≃ (ZMod N × ZMod N) where
  toFun a := (a 0,a 1)
  invFun a := ![a.1,a.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv a := rfl

private theorem chosenJinArchBlock {T J : Type} [AddCommGroup T] [Fintype J]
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

private theorem chosenJinArchX {T J : Type} [AddCommGroup T] [Fintype J]
    (π : ℂ →+ T) (Λ quasi : ℤ × ℤ →+ ℂ) (onto : Function.Surjective π)
    (hinj : Function.Injective Λ) (exactness : ∀ w, π w = 0 ↔ ∃ a, Λ a = w)
    (ω₁ ω₂ : ℂ) (period_eq : ∀ k, Λ k = k.1 * ω₁ + k.2 * ω₂)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * ω₁ + b * ω₂)
    (K : Set ℂ) (hK : IsCompact K) (cover : ∀ t, ∃ z ∈ K, π z = t)
    (S U : ℂ → ℂ) (h : SigmaPeriods S Λ quasi) (hu : Continuous U)
    (hz : ∀ z, S z = 0 → π z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : Type} [AddCommGroup B] {N : ℕ} [NeZero N]
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (emb : B →+ T) (_ : Function.Injective emb) (X : B → ℂ)
    (_ : ∀ b z, b ≠ 0 → π z = emb b → S z ≠ 0 → X b = U z / S z ^ 2)
    (D : J → B) (x : B) (e : (Fin 2 → ZMod N) ≃ (ZMod N × ZMod N)),
    ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ Fintype.card (Option (Bool × J)) ∧
      ∀ a ∉ bad, let y := x + (β.symm (e a)).val
        y ≠ 0 ∧ ‖X y‖ ≤ C*N^2 ∧ ∀ j, y + D j ≠ 0 ∧ y - D j ≠ 0 ∧
          ‖X (y + D j)‖ ≤ C*N^2 ∧ ‖X (y - D j)‖ ≤ C*N^2 := by
  obtain ⟨ρ,hr,_,grid⟩ := chosenJinArchBlock (J:=J) π Λ onto hinj exactness
    ω₁ ω₂ period_eq span
  obtain ⟨C,hC,bound⟩ := markedArchCurveX π K hK cover S U h hu hz
  refine ⟨C/ρ^2,by positivity,?_⟩
  intro B _ N _ β emb hemb X eq D x e
  obtain ⟨bad,hbad,safe⟩ := grid β emb hemb D x e
  refine ⟨bad,hbad,?_⟩
  intro a ha y
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have he := div_pos hr hn
  have H (b : B) (hb : archAway π emb (ρ/N) b) : ‖X b‖ ≤ C/ρ^2*N^2 := by
    refine (bound emb X eq he b hb).trans_eq ?_
    rw [div_pow,div_div_eq_mul_div]
    ring
  obtain ⟨hy,hj⟩ := safe a ha
  exact ⟨hy.ne he,H y hy,fun j =>
    ⟨(hj j).1.ne he,(hj j).2.ne he,H _ (hj j).1,H _ (hj j).2⟩⟩

theorem chosenJinBadSource {K : Type} [Field K] [NumberField K]
    (D : ArchGridsSource) (M : ManyNodeVectorModel K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type} [Field F] [NumberField F] [Algebra K F]
      {N : ℕ} [NeZero N] (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
      (X : M.A.pointsOver F → F) (v : InfinitePlace F),
      D.Embed M v.embedding X → ∀ C' : ℝ, C ≤ C' → ∀ x, (chosenJinBadVec β X v C' x).card ≤ 1 := by
  obtain ⟨C,hC,run⟩ := chosenJinArchX (J:=Empty) D.π D.Λ D.quasi D.onto
    D.hinj D.exactness D.P.a D.P.b D.eqP D.span D.K D.hK D.cover D.S D.U D.h D.hu D.hz
  refine ⟨C,hC,?_⟩
  intro F _ _ _ N _ β X v emb C' hC' x
  obtain ⟨bad,hbad,good⟩ := run β emb.emb emb.inj (fun b => v.embedding (X b)) emb.xeq
    (fun j : Empty => j.elim) x chosenJinPair
  refine (card_le_card (t:=bad) ?_).trans (by simpa using hbad)
  intro a ha
  by_contra hn
  have h := good a hn
  exact (mem_filter.mp ha).2 ⟨h.1,h.2.1.trans (mul_le_mul_of_nonneg_right hC' (sq_nonneg _))⟩

theorem chosenJinBadUniform {K : Type} [Field K] [NumberField K]
    (D : Bool → (K →ₐ[ℚ] ℂ) → ArchGridsSource) (M : Bool → ManyNodeVectorModel K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type} [Field F] [NumberField F] [Algebra K F]
      {N : ℕ} [NeZero N] (j : Bool) (β : killedBy N ((M j).A.pointsOver F) ≃+ ZMod N × ZMod N)
      (X : (M j).A.pointsOver F → F) (v : InfinitePlace F),
      (D j (v.embedding.comp (algebraMap K F)).toRatAlgHom).Embed (M j) v.embedding X →
      ∀ x, (chosenJinBadVec β X v C x).card ≤ 1 := by
  choose C _ run using fun a : Bool × (K →ₐ[ℚ] ℂ) => chosenJinBadSource (D a.1 a.2) (M a.1)
  obtain ⟨H,hH⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 0 H,le_max_left _ _,?_⟩
  intro F _ _ _ N _ j β X v emb
  exact run (j,(v.embedding.comp (algebraMap K F)).toRatAlgHom) β X v emb _
    ((hH (Set.mem_range_self _)).trans (le_max_right _ _))
end
end Q484.HeightFull
