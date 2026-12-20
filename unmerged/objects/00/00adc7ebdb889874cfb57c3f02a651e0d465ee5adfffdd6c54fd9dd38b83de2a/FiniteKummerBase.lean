import Q484.HeightFull.FiniteKummer
namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section
variable {K L G : Type} [Field K] [Field L] [Algebra K L] [Group G]

variable [CharZero K] [IsAlgClosed L]

private theorem fixing_index (F : IntermediateField K L) [FiniteDimensional K F]
    (f : G →* (L ≃ₐ[K] L)) :
    0 < (F.fixingSubgroup.comap f).index ∧
    (F.fixingSubgroup.comap f).index ≤ Module.finrank K F := by
  classical
  let H := F.fixingSubgroup.comap f
  let r : G ⧸ H → (F →ₐ[K] L) := fun x => (f x.out).toAlgHom.comp F.val
  have hr : Function.Injective r := by
    intro x y e
    have he : (x.out : G ⧸ H) = (y.out : G ⧸ H) := by
      apply QuotientGroup.eq.mpr
      change f (x.out⁻¹ * y.out) ∈ F.fixingSubgroup
      rw [map_mul,map_inv]
      intro a
      have eq : f x.out a.val = f y.out a.val := DFunLike.congr_fun e a
      change (f x.out).symm (f y.out a.val) = a.val
      rw [← eq,AlgEquiv.symm_apply_apply]
    simpa using he
  letI := Finite.of_injective r hr
  rw [Subgroup.index_eq_card]
  exact ⟨Nat.card_pos, (Nat.card_le_card_of_injective r hr).trans (by rw [Nat.card_eq_fintype_card,AlgHom.card])⟩


variable {I : Type} [DecidableEq L] [DecidableEq K]
  (W : WeierstrassCurve.Affine K) (P : I → W.Point)

local notation "A" => Point (W.baseChange L)

private def rawDifference (N : ℕ) (Q : I → A)
    (hQ : ∀ i, N • Q i = weierstrassBasePoint W L (P i)) :
    Additive (weierstrassKernel W L N) →+ (I → killedBy N A) := by
  let := weierstrassAction W L
  let d : weierstrassKernel W L N → I → killedBy N A :=
    fun g i => ⟨g.val • Q i - Q i, divisionDifference_mem N _ (Q i) (hQ i)
      (weierstrassBasePoint_fixed W L (P i)) g.val⟩
  refine { toFun := fun g => d g.toMul, map_zero' := ?_, map_add' := ?_ }
  · funext i
    apply Subtype.ext
    change (1 : L ≃ₐ[K] L) • Q i - Q i = 0
    rw [one_smul,sub_self]
  intro g h
  funext i
  apply Subtype.ext
  have he : g.toMul.val • (h.toMul.val • Q i - Q i) =
      h.toMul.val • Q i - Q i := g.toMul.property (d h.toMul i)
  rw [smul_sub] at he
  change (g.toMul.val * h.toMul.val) • Q i - Q i =
    g.toMul.val • Q i - Q i + (h.toMul.val • Q i - Q i)
  rw [mul_smul, ← he]
  abel

theorem finiteKummerBound_over (F : IntermediateField K L) [FiniteDimensional K F]
    {C : ℕ} (bound : finiteKummerBound W L P C)
    (N : ℕ) (hN : 0 < N) (Q : I → A) (hQ : ∀ i, N • Q i = weierstrassBasePoint W L (P i)) :
    ∃ H : AddSubgroup (I → killedBy N A), 0 < H.index ∧ H.index ≤ Module.finrank K F * C ∧
      ∀ t ∈ H, ∃ g : weierstrassKernel W L N, g.val ∈ F.fixingSubgroup ∧ ∀ i,
        Point.map (W' := W) g.val.toAlgHom (Q i) - Q i = (t i).val := by
  obtain ⟨H,hH,hle,hr⟩ := bound N hN Q hQ
  let f := rawDifference W P N Q hQ
  have hsub : H ≤ f.range := by
    intro t ht
    obtain ⟨g,hg⟩ := hr t ht
    exact ⟨Additive.ofMul g,funext fun i => Subtype.ext (hg i)⟩
  let B := (F.fixingSubgroup.comap (weierstrassKernel W L N).subtype).toAddSubgroup
  have hB : 0 < B.index ∧ B.index ≤ Module.finrank K F := by
    dsimp only [B]
    rw [Subgroup.index_toAddSubgroup]
    exact fixing_index F _
  have d : (B.map f).index ∣ B.index * H.index := by
    rw [AddSubgroup.index_map]
    exact Nat.mul_dvd_mul (AddSubgroup.index_dvd_of_le le_sup_left) (AddSubgroup.index_dvd_of_le hsub)
  have pos := Nat.mul_pos hB.1 hH
  refine ⟨B.map f,Nat.pos_of_dvd_of_pos d pos,(Nat.le_of_dvd pos d).trans (Nat.mul_le_mul hB.2 hle),?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨g.toMul,hg,fun _ => rfl⟩

theorem adelicKummer_index_over (F : IntermediateField K L) [FiniteDimensional K F]
    [IsGalois K L] [Algebra.IsAlgebraic K L]
    (q : Nat.Primes → ℕ → I → A)
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint W L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : A => m • a))
    {C : ℕ} (bound : finiteKummerBound W L P C) :
    let B := (F.fixingSubgroup.comap (allTorsionKernel W L).subtype).toAddSubgroup
    let H := B.map (adelicKummerMap W L P q hq step)
    0 < H.index ∧ H.index ≤ Module.finrank K F * C := by
  intro B H
  obtain ⟨hp,hc⟩ := adelicKummer_index_of_finite W L P q hq step div bound
  have hB : 0 < B.index ∧ B.index ≤ Module.finrank K F := by
    dsimp only [B]
    rw [Subgroup.index_toAddSubgroup]
    exact fixing_index F _
  have d : H.index ∣ B.index * (adelicKummerMap W L P q hq step).range.index := by
    dsimp only [H]
    rw [AddSubgroup.index_map]
    exact Nat.mul_dvd_mul (AddSubgroup.index_dvd_of_le le_sup_left) dvd_rfl
  have pos := Nat.mul_pos hB.1 hp
  exact ⟨Nat.pos_of_dvd_of_pos d pos,(Nat.le_of_dvd pos d).trans (Nat.mul_le_mul hB.2 hc)⟩

#print axioms finiteKummerBound_over
#print axioms adelicKummer_index_over
end
end Q484.Height
