import Q484.CrystalFull.TransportLineFunctor
import Q484.CrystalFull.TransportCrystalCompare
import Q484.CrystalFull.TransportFullResidue
import Q484.CrystalFull.TransportSecondReference
import Q484.Crystal.TraceTransportBallComplete
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing Filter
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option quotPrecheck false
local notation "Ball" => traceTransportBall K
local notation "emb" => (traceTransportBall K).subtype
set_option maxHeartbeats 8500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
noncomputable def transportFiniteComplete (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] :
    IsAdicComplete (Ideal.span {(p:Ball)}) Ball := by
  apply trace_transport_ball_complete (K:=K) p
  · exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  · rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one

theorem transportFiniteFunctor (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K]
    (A B C D : WeierstrassCurve Ball) [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic]
    (ab : B.map (residue _) = A.map (residue _)) (cd : D.map (residue _) = C.map (residue _)) :
    letI := transport_ball_algebra p K
    letI := transportFiniteComplete (K:=K) p
    ∃ (r : ℕ), Nat.card (ResidueField Ball) = p^r ∧
    ∃ (hball : ¬ IsUnit (p:Ball)) (W Z : WeierstrassCurve Ball)
      (_ : W.IsElliptic) (_ : Z.IsElliptic),
      W.map (residue _) = A.map (residue _) ∧ Z.map (residue _) = C.map (residue _) ∧
    ∃ S T, TransportLineIntrinsic A B S ∧ TransportLineIntrinsic C D T ∧
      (S⁻¹).det = 1 ∧ (T⁻¹).det = 1 ∧
      (∀ X, CrystalShortCompare p r A B W X ↔ X = S⁻¹) ∧
      (∀ Y, CrystalShortCompare p r C D Z Y ↔ Y = T⁻¹) ∧
    ∀ X Y : Matrix (Fin 2) (Fin 2) Ball,
    (∀ᶠ m : ℕ in atTop,
      ∀ (l : TraceFrobRelated p (r*m) A W) (j : TraceFrobRelated p (r*m) B W)
        (k : TraceFrobRelated p (r*m) C Z) (t : TraceFrobRelated p (r*m) D Z) (n : ℕ),
      let π := Ideal.Quotient.mk ((Ideal.span {(p:Ball)})^(n+1))
      TransportArrowCrys ((l.matrix hball).map π) ((j.matrix hball).map π)
        ((k.matrix hball).map π) ((t.matrix hball).map π) (X.map π) (Y.map π)) →
    traceGauge (transportShortEntry D) * Y.map emb * traceGauge (-transportShortEntry B) * S =
      T * (traceGauge (transportShortEntry C) * X.map emb * traceGauge (-transportShortEntry A)) := by
  letI := transport_ball_algebra p K
  have hπ : ‖(p:K)‖ = 1/(p:ℝ) := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one,Padic.norm_p,one_div]
  have small : ‖(p:K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
  letI := trace_transport_ball_complete (K:=K) p
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) small
  let k : Subfield (ResidueField Ball) := ⊤
  obtain ⟨fin,ch,card,E,E',ge,ge',ea,ec⟩ := transport_full_residue p A C
  obtain ⟨R,_,_,comp,δ,sur,ker,red,L,hL,gl,r,cr,hq,hpow,hx,cm,hu,hball,hf,inj,hp⟩ :=
    transport_unramified_pick hπ k E
  let f := (traceTransportBall K).subtype.comp R.val.toRingHom
  obtain ⟨M,gm,_,hm⟩ := transportSecondReference (p:=p) (S:=R) δ sur ker red hf E'
  have ha : A.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf)) := by
    rw [ea,← hL]
    ext1 <;> exact red _
  have hc := ec.trans hm.symm
  let W := (jetModelUniversal L).map (traceIntegralConstant f hf)
  let Z := (jetModelUniversal M).map (traceIntegralConstant f hf)
  obtain ⟨S,hs,ds,cs⟩ := transportCrystalCompare hq hpow hx hu hball f hf inj hp hπ L A B ha (ab.trans ha)
  obtain ⟨T,ht,dt,ct⟩ := transportCrystalCompare hq hpow hx hu hball f hf inj hp hπ M C D hc (cd.trans hc)
  refine ⟨r,card.symm.trans cr,hball,W,Z,inferInstance,inferInstance,?_,?_,S,T,hs,ht,ds,dt,cs,ct,?_⟩
  · rw [ha]
    ext1 <;> simp [W,jetModelUniversal,WeierstrassCurve.map,traceIntegralConstant] <;> rfl
  · rw [hc]
    ext1 <;> simp [Z,jetModelUniversal,WeierstrassCurve.map,traceIntegralConstant] <;> rfl
  exact transportLineFunctor hq hpow hx hu hball f hf inj hp hπ L M A B C D ha (ab.trans ha)
    hc (cd.trans hc) S T hs ht
#print axioms transportFiniteFunctor
end Q484.CrystalFull
