import Q484.CrystalFull.JetModelDivisionBound
import Q484.CrystalFull.JetLabelDivision
import Q484.JointCrystal.ManyRealCostInjective
namespace Q484.CrystalFull
open Q484.Crystal Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
set_option maxHeartbeats 1600000

theorem jetModelReduceCount {A K k : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K] [DecidableEq K] [Field k] [DecidableEq k]
    (W : WeierstrassCurve A) (π : A →+* k) [(W.map π).IsElliptic]
    (E : WeierstrassCurve K) (D : WeierstrassCurve k)
    (he : E = W.map (algebraMap A K)) (hd : D = W.map π)
    (r : E.toAffine.Point → D.toAffine.Point) (hr : TracePointResidue (algebraMap A K) π E D r)
    (n : ℕ) (unit : IsUnit (n:A))
    (count : Nat.card {P : E.toAffine.Point // n • P = 0} = n^2)
    (src : JetModelDivisionTest E n) (dst : ∀ d : ℕ, (d:k) ≠ 0 → JetModelDivisionTest D d) :
    Nat.card {P : D.toAffine.Point // n • P = 0} = n^2 := by
  subst E D
  let i := algebraMap A K
  let V := W.map i
  let U := W.map π
  have int (P : V.toAffine.Point) (np : P ≠ 0) (hp : n • P = 0) :=
    jetLabelDivisionPoint (K:=K) W unit P np (by
      cases P with
      | zero => exact (np rfl).elim
      | some x y h => exact (src x y h).mp hp)
  have red (P : V.toAffine.Point) (np : P ≠ 0) (hp : n • P = 0) :
      r P ≠ 0 ∧ n • r P = 0 ∧ ∀ b : Bool, ∀ a : A, i a = affineCoords _ P b →
        π a = affineCoords _ (r P) b := by
    obtain ⟨x,y,hx,hy⟩ := int P np hp
    cases P with
    | zero => exact (np rfl).elim
    | some u v h =>
      change i x = u at hx
      change i y = v at hy
      subst u v
      obtain ⟨g,rg⟩ := hr.integral x y h
      rw [rg]
      refine ⟨(fun e => by cases e),(dst n (by simpa using (unit.map π).ne_zero) _ _ g).mpr ?_,?_⟩
      · have eq := (src _ _ h).mp hp
        rw [WeierstrassCurve.map_ΨSq,Polynomial.eval_map_apply] at eq ⊢
        rw [(IsFractionRing.injective A K) (eq.trans (map_zero i).symm),map_zero]
      · intro b a ha
        cases b
        · exact congrArg π (IsFractionRing.injective A K (show i a = i x from ha))
        · exact congrArg π (IsFractionRing.injective A K (show i a = i y from ha))
  let s : {P : V.toAffine.Point // n • P = 0} → {P : U.toAffine.Point // n • P = 0} :=
    fun p => ⟨r p.val,by
      by_cases h : p.val = 0
      · rw [h,show r 0 = 0 from hr.origin,smul_zero]
      exact (red _ h p.property).2.1⟩
  have inj : Function.Injective s := by
    intro p q eq
    have e : r p.val = r q.val := congrArg Subtype.val eq
    apply Subtype.ext
    by_cases hp : p.val = 0
    · rw [hp]
      by_contra h
      exact (red _ (Ne.symm h) q.property).1 (e.symm.trans ((congrArg r hp).trans hr.origin))
    by_cases hq : q.val = 0
    · exact ((red _ hp p.property).1 (e.trans ((congrArg r hq).trans hr.origin))).elim
    refine many_real_cost_injective (L:=K) π W n (fun t nt ht => ?_) _ _ hp hq p.property q.property ?_
    · obtain ⟨a,b,ha,_⟩ := int t nt ht
      exact ⟨a,ha⟩
    · intro b a c ha hc
      rw [(red _ hp p.property).2.2 b a ha,(red _ hq q.property).2.2 b c hc,e]
  obtain ⟨fin,le⟩ := jetModelDivisionBound U n (by simpa using (unit.map π).ne_zero) dst
  letI : Finite {P : U.toAffine.Point // n • P = 0} := fin
  exact le_antisymm le (count.symm.le.trans (Nat.card_le_card_of_injective _ inj))
end Q484.CrystalFull
