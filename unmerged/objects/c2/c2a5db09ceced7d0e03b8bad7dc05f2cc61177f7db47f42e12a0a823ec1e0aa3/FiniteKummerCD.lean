import Q484.HeightFull.FiniteKummer
import Q484.Readout.CDLevels

namespace Q484.Height
open WeierstrassCurve.Affine Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj
noncomputable section

private theorem index_card_kernel {G : Type} [AddCommGroup G] [Finite G] (f : G →+ G) :
    f.range.index = Nat.card f.ker := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card f.range from Nat.card_pos)
  rw [AddSubgroup.index_mul_card, mul_comm, ← Nat.card_congr
    (QuotientAddGroup.quotientKerEquivRange f).toEquiv, ← AddSubgroup.index_eq_card,
    AddSubgroup.index_mul_card]

variable {I K L : Type} [Finite I] [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
    (P : I → W.Point)
local notation "E" => Point (W.baseChange L)

theorem finiteKummerBound_of_scalar
    (count : ∀ N : ℕ, N ≠ 0 → Nat.card (killedBy N E) = N ^ 2)
    (c : ℕ) (hc : 0 < c)
    (lower : ∀ N : ℕ, 0 < N → ∀ Q : I → E,
      (∀ i, N • Q i = weierstrassBasePoint W L (P i)) →
      ∀ t : I → killedBy N E, ∃ g : weierstrassKernel W L N, ∀ i,
        Point.map (W' := W) g.val.toAlgHom (Q i) - Q i = c • (t i).val) :
    finiteKummerBound W L P ((c ^ 2) ^ Nat.card I) := by
  intro N hN Q hQ
  have fin (m : ℕ) (hm : 0 < m) : Finite (killedBy m E) :=
    Nat.finite_of_card_ne_zero (by rw [count m hm.ne']; exact pow_ne_zero _ hm.ne')
  let := fin N hN
  let := fin c hc
  let f : (I → killedBy N E) →+ (I → killedBy N E) :=
    { toFun := fun t => c • t
      map_zero' := smul_zero _
      map_add' := fun _ _ => smul_add _ _ _ }
  let r : f.ker → I → killedBy c E := fun x i => ⟨(x.val i).val, by
    have hx : f x.val = 0 := x.property
    exact congrArg Subtype.val (congrFun hx i)⟩
  have hr : Function.Injective r := fun _ _ h =>
    Subtype.ext (funext fun i => Subtype.ext (congrArg (fun z : killedBy c E => z.val) (congrFun h i)))
  have hcard := Nat.card_le_card_of_injective r hr
  rw [Nat.card_fun,count c hc.ne'] at hcard
  refine ⟨f.range,by rw [index_card_kernel]; exact Nat.card_pos,
    by rw [index_card_kernel]; exact hcard,?_⟩
  rintro _ ⟨t,rfl⟩
  exact lower N hN Q hQ t

theorem finiteKummerBound_of_intersection
    (count : ∀ N : ℕ, N ≠ 0 → Nat.card (killedBy N E) = N ^ 2)
    (A : AbelianVariety K) (R : A.points)
    (e : A.pointsOver L ≃+ (I → E))
    (he : ∀ g : L ≃ₐ[K] L, ∀ y : A.pointsOver L, ∀ i,
      e (g • y) i = Point.map (W' := W) g.toAlgHom (e y i))
    (hR : ∀ i, e (A.extend L R) i = weierstrassBasePoint W L (P i))
    (hd : ∀ f ∈ cdEndos A L, f (A.extend L R, 0) = 0 → ∀ a : A.pointsOver L, f (a, 0) = 0)
    (cd : CD17 A R L) :
    ∃ c : ℕ, 0 < c ∧ finiteKummerBound W L P ((c ^ 2) ^ Nat.card I) := by
  obtain ⟨c,hc,lower⟩ := cd
  refine ⟨c,hc,finiteKummerBound_of_scalar W P count c hc ?_⟩
  intro N hN Q hQ t
  by_cases hi : Nonempty I
  · have lift : ∀ x : I → E, (∀ i, N • x i = 0) → N • e.symm x = 0 := by
      intro x hx
      apply e.injective
      rw [map_nsmul,e.apply_symm_apply,map_zero]
      exact funext hx
    have q : N • e.symm Q = A.extend L R := by
      apply e.injective
      rw [map_nsmul,e.apply_symm_apply]
      exact funext fun i => (hQ i).trans (hR i).symm
    obtain ⟨g,fix,move⟩ := cd_project A R _ N c q (cdEndos A L)
      hd (cdSecondProjection_mem A L)
      (lower N hN _) _ (lift (fun i => (t i).val) (fun i => (t i).property))
    have hg : g ∈ weierstrassKernel W L N := by
      intro y
      let i := Classical.choice hi
      have eq := congrArg (fun z => e z i) (fix _ (lift (fun _ => y.val) (fun _ => y.property)))
      simp only [he,e.apply_symm_apply] at eq
      exact eq
    refine ⟨⟨g,hg⟩,fun i => ?_⟩
    have eq := congrArg (fun z => e z i) move
    simp only [he,map_add,map_nsmul,e.apply_symm_apply,Pi.add_apply,Pi.smul_apply] at eq
    change Point.map (W' := W) g.toAlgHom (Q i) - Q i = _
    rw [eq,add_sub_cancel_left]
  · exact ⟨1,fun i => (hi ⟨i⟩).elim⟩

theorem finiteKummerBound_of_CD17
    (count : ∀ N : ℕ, N ≠ 0 → Nat.card (killedBy N E) = N ^ 2)
    (A : AbelianVariety K) (R : A.points)
    (e : A.pointsOver L ≃+ (I → E))
    (he : ∀ g : L ≃ₐ[K] L, ∀ y : A.pointsOver L, ∀ i,
      e (g • y) i = Point.map (W' := W) g.toAlgHom (e y i))
    (hR : ∀ i, e (A.extend L R) i = weierstrassBasePoint W L (P i))
    (hd : DenseRange (fun n : ℤ => pointSupport A.variety (n • R).toMul))
    (cd : CD17 A R L) :
    ∃ c : ℕ, 0 < c ∧ finiteKummerBound W L P ((c ^ 2) ^ Nat.card I) :=
  finiteKummerBound_of_intersection W P count A R e he hR (cd_dense_values A R hd) cd

#print axioms finiteKummerBound_of_CD17
end
end Q484.Height
