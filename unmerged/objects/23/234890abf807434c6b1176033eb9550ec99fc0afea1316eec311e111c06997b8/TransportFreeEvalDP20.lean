import Q484.CrystalFull.TransportFreeDivided20
import Q484.CrystalFull.TransportFreeFlowActual20
import Q484.CrystalFull.TransportFreeGenerators20
namespace Q484.CrystalFull
open DividedPowerAlgebra
noncomputable section
variable {U : Type*} [CommRing U] {I : Ideal U} (d : DividedPowers I)

def freeDivided20 : DividedPowers (I.comap (freeEval d 0 I.zero_mem).toRingHom) :=
  (freePDFlow d).divided d

theorem freeBase_isDP20 :
    d.IsDPMorphism (freeDivided20 d) (algebraMap U (DividedPowerAlgebra U U)) := by
  have hm (a : U) (ha : a ∈ I) :
      (freePDFlow d).ε (algebraMap U (DividedPowerAlgebra U U) a) ∈ I := by
    have eq : (freePDFlow d).ε (algebraMap U (DividedPowerAlgebra U U) a) = a :=
      (freePDFlow d).ε.commutes a
    rw [eq]
    exact ha
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun a ha => hm a ha), ?_⟩
  intro n a ha
  exact ((freePDFlow d).divided_apply d (hm a ha) n).trans (freePDFlow_const d ha n)

#print axioms freeBase_isDP20

theorem freeDivided20_dp (n : ℕ) :
    (freeDivided20 d).dpow n (dp U 1 (1:U)) = dp U n (1:U) := by
  have hx : (freePDFlow d).ε (dp U 1 (1:U)) ∈ I := by
    change freeEval d 0 I.zero_mem (dp U (0+1) (1:U)) ∈ I
    rw [freeEval_zero_succ]
    exact I.zero_mem
  exact ((freePDFlow d).divided_apply d hx n).trans (freePDFlow_dp d n)

theorem freeEval_isDP20 (a : U) (ha : a ∈ I) :
    (freeDivided20 d).IsDPMorphism d (freeEval d a ha).toRingHom := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (freePDGenerators_span d) ?_ ?_
  · rintro y (⟨b,hb,rfl⟩ | ⟨n,rfl⟩)
    · change freeEval d a ha (algebraMap U _ b) ∈ I
      rw [AlgHom.commutes]
      exact hb
    · change freeEval d a ha (dp U (n+1) (1:U)) ∈ I
      rw [freeEval_dp]
      exact d.dpow_mem (Nat.succ_ne_zero n) ha
  · rintro n y (⟨b,hb,rfl⟩ | ⟨m,rfl⟩)
    · have h : (freePDFlow d).ε (algebraMap U (DividedPowerAlgebra U U) b) ∈ I := by
        rw [AlgHom.commutes]
        exact hb
      have h' := ((freePDFlow d).divided_apply d h n).trans (freePDFlow_const d hb n)
      change freeEval d a ha (((freePDFlow d).divided d).dpow n (algebraMap U _ b)) =
        d.dpow n (freeEval d a ha (algebraMap U _ b))
      rw [h',AlgHom.commutes,AlgHom.commutes] <;> rfl
    · have ht : dp U 1 (1:U) ∈ I.comap (freeEval d 0 I.zero_mem).toRingHom := by
        change freeEval d 0 I.zero_mem (dp U (0+1) (1:U)) ∈ I
        rw [freeEval_zero_succ]
        exact I.zero_mem
      have eq := (freeDivided20 d).dpow_comp (m:=n) (Nat.succ_ne_zero m) ht
      rw [freeDivided20_dp,freeDivided20_dp] at eq
      change freeEval d a ha ((freeDivided20 d).dpow n (dp U (m+1) (1:U))) =
        d.dpow n (freeEval d a ha (dp U (m+1) (1:U)))
      rw [eq,map_mul,map_natCast,freeEval_dp,freeEval_dp,d.dpow_comp (Nat.succ_ne_zero m) ha]
#print axioms freeEval_isDP20
end
end Q484.CrystalFull
