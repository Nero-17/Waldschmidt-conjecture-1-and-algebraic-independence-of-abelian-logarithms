import Q484.CrystalFull.TransportPathDescend
import Q484.CrystalFull.TransportValueDescend
import Q484.CrystalFull.TransportJetMap
namespace Q484.CrystalFull
open PowerSeries
variable {K E : Type} [NormedField K] [NormedField E] [CharZero K] [CharZero E]
    [IsUltrametricDist K] [IsUltrametricDist E] [CompleteSpace K] [CompleteSpace E]
set_option maxHeartbeats 3000000
set_option Elab.async false
theorem TransportLineEndpoint.descend (ι : K →+* E) (hi : Isometry ι)
    {A B : Polynomial K} {u : K} {T : Matrix (Fin 2) (Fin 2) E}
    (h : TransportLineEndpoint (A.map ι) (B.map ι) (ι u) T) :
    ∃ U, TransportLineEndpoint A B u U ∧ U.map ι = T := by
  obtain ⟨h',L,c,e,init,flow⟩ := h
  have hn : (A^3-27*B^2).eval 0 ≠ 0 := by
    intro he
    apply h'
    have hd : (A^3-27*B^2).map ι = (A.map ι)^3-27*(B.map ι)^2 := by
      simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_ofNat]
    rw [← hd,← map_zero ι,Polynomial.eval_map_apply,he,map_zero]
  let r := jetStandardBase (σ:=Unit) (RingHom.id K) A B hn
  let r' := jetStandardBase (σ:=Unit) (RingHom.id E) (A.map ι) (B.map ι) h'
  obtain ⟨ha,hb,hk⟩ := jetStandardBase_map ι A B hn h'
  have eq : (!![r.α,r.β;-r.k,-r.α]).map (PowerSeries.map ι) =
      !![r'.α,r'.β;-r'.k,-r'.α] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [r,r',ha,hb,hk]
  obtain ⟨P,hP,ip,fp⟩ := transport_path_descend ι !![r.α,r.β;-r.k,-r.α] L init
    (by rw [eq]; exact flow)
  subst L
  obtain ⟨conv,val⟩ := transport_value_descend ι hi u P c
  exact ⟨_,⟨hn,P,conv,rfl,ip,fp⟩,val.trans e⟩
#print axioms TransportLineEndpoint.descend
end Q484.CrystalFull
