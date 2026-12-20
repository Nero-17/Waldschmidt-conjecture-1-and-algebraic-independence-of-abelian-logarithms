import Q484.CrystalFull.TransportReferenceJointDescent
import Q484.CrystalFull.TransportShiftConclude
import Q484.CrystalFull.TransportIntegralReductionReads
import Q484.CrystalFull.TransportOpenVerticalActual
import Q484.CrystalFull.TransportVerticalLocal
import Q484.CrystalFull.TransportOriginalPull
namespace Q484.Crystal
open MvPowerSeries Filter IsLocalRing Q484.CrystalFull
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 18000000

set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

set_option synthInstance.maxHeartbeats 240000
theorem transport_lift_comparison_actual
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)] [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α]
    (H H' : WeierstrassCurve O) [H.IsElliptic] [H'.IsElliptic]
    (D : WeierstrassCurve (ResidueField O)) [D.IsElliptic]
    (red : H.map (residue O) = D) (red' : H'.map (residue O) = D)
    (E E' : WeierstrassCurve F) [E.IsElliptic] [E'.IsElliptic]
    (gen : H.map (algebraMap O F) = E) (gen' : H'.map (algebraMap O F) = E')
    (a : AddMonoid.End E.toAffine.Point) (a' : AddMonoid.End E'.toAffine.Point)
    (V V' : Bool × Bool → MvPolynomial Bool F)
    (ga : represents E V a) (ga' : represents E' V' a')
    (P₀ P₀' : Matrix (Fin 2) (Fin 2) F)
    (act : LiftShortAction E a P₀) (act' : LiftShortAction E' a' P₀')

    [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (ψ : AddMonoid.End D.toAffine.Point) (rat : TraceRationalMap ψ) (ne : ψ ≠ 0)
    (r₀ : E.toAffine.Point →+ D.toAffine.Point) (sr₀ : Function.Surjective r₀)
    (spec₀ : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D r₀)
    (cm₀ : ∀ x, r₀ (a x) = ψ (r₀ x))
    (r₂ : E'.toAffine.Point →+ D.toAffine.Point) (sr₂ : Function.Surjective r₂)
    (spec₂ : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E' D r₂)
    (cm₂ : ∀ x, r₂ (a' x) = ψ (r₂ x)) :
    ∃ c : O,
    let T := transportVertical c • H
    let T' := transportVertical c • H'
    let D₂ := transportVertical (residue O c) • D
    let Z₀ : WeierstrassCurve F := T.map (algebraMap O F)
    let Z₀' : WeierstrassCurve F := T'.map (algebraMap O F)
    ∀ extra₂, TransportShiftConclusion (p:=p) O ι α T T' D₂ P₀ P₀' Z₀ Z₀' {c} extra₂ := by
  letI := transport_ball_algebra p K
  letI : CharP (ResidueField (traceTransportBall K)) p := by
    have hz : (p : ResidueField (traceTransportBall K)) = 0 := by
      rw [← map_natCast (ResidueField.map α),CharP.cast_eq_zero,map_zero]
    have he := CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) hz
    rw [← he]
    exact ringChar.charP _
  letI : IsAlgClosed (ResidueField O) := trace_residue_closed O
  obtain ⟨decE,decE',decD,A,A',B,w,w',pull,hw,hw',hp,hpow,hpow',hpowψ,comm₀,comm₂⟩ :=
    transport_original_pull E E' D a a' ψ V V' ga ga' rat ne r₀ r₂ cm₀ cm₂
  obtain ⟨bad,finbad,glue⟩ := transport_integral_glue_two O ι α hvα H gen red a ψ V ga rat ne
    r₀ sr₀ spec₀ comm₀ 1 A w hpow H' gen' red' a' ψ V' ga' rat ne r₂ sr₂ spec₂ comm₂ 1 A' w' hpow' p
  obtain ⟨z,hz⟩ := finbad.exists_notMem
  obtain ⟨c,hc,left,right⟩ := glue z hz
  refine ⟨c,?_⟩
  intro T T' D₂ Z₀ Z₀' extra₂
  obtain ⟨m₀,m₂,b,b',ab,ab',mx,my,mx',my',sq,sq',du,atlas,u,G,hu,gu,du',atlas',u',G',hu',gu',data⟩ :=
    transport_lift_shift_pair hπ O ι α hvα H H' D red red' E E' gen gen'
      A A' a a' V V' ga ga' P₀ P₀' act act' w w' hw hw' c
  letI : Algebra O E.toAffine.FunctionField := ((algebraMap F E.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
  letI : Algebra O E'.toAffine.FunctionField := ((algebraMap F E'.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
  let x := traceGenericX E.toAffine
  let y := traceGenericY E.toAffine - algebraMap F E.toAffine.FunctionField (algebraMap O F c)
  let x₂ := traceGenericX E'.toAffine
  let y₂ := traceGenericY E'.toAffine - algebraMap F E'.toAffine.FunctionField (algebraMap O F c)
  let x₃ := traceGenericX D.toAffine
  let y₃ := traceGenericY D.toAffine - algebraMap (ResidueField O) D.toAffine.FunctionField (residue O c)
  obtain ⟨f,g,sf,sg,kf,kg,fc,fx,fy,gz,compat,small⟩ :=
    transport_open_vertical_actual O E D A B H gen red c _ rfl
  obtain ⟨f₂,g₂,sf₂,sg₂,kf₂,kg₂,fc₂,fx₂,fy₂,gz₂,compat₂,small₂⟩ :=
    transport_open_vertical_actual O E' D A' B H' gen' red' c _ rfl
  have at₀ := transport_vertical_local_at O a ψ V ga rat ne r₀ sr₀ spec₀ comm₀ 1 A B w pull hpow hpowψ c _ rfl f fc fx fy
  have at₂ := transport_vertical_local_at O a' ψ V' ga' rat ne r₂ sr₂ spec₂ comm₂ 1 A' B w' pull hpow' hpowψ c _ rfl f₂ fc₂ fx₂ fy₂
  obtain ⟨aff,inf⟩ := transport_vertical_local_split (O:=↥O) x y (w x) (w y) left
  obtain ⟨aff₂,inf₂⟩ := transport_vertical_local_split (O:=↥O) x₂ y₂ (w' x₂) (w' y₂) right
  have models := data extra₂ f g sf kf (fy _ rfl) (gz _ rfl) sg compat
    f₂ g₂ sf₂ kf₂ (fy₂ _ rfl) (gz₂ _ rfl) sg₂ compat₂ (pull y₃) at₀ at₂ aff inf aff₂ inf₂
  refine transport_shift_conclude (p:=p) O ι α T T' D₂ P₀ P₀' (Z₀:=Z₀) (Z₀':=Z₀') u u'
    x y x₂ y₂ (w x) (w y) (w' x₂) (w' y₂) x₃ y₃ {c} extra₂ f g f₂ g₂ models ?_
  unfold TransportShiftDescent
  intro _ _ _ _ d d₂ bd bd₂ e e₂ m fd nd gb fe k₀ fin sur ext₂ coeffs S ext₁ given given₂ δ X X' good good'
    eqX eqX' D₁ D₁' hX hX' u₁ u₁' ρ eqρ R finit free compR γ surγ kerγ redγ J₀ goodJ hj r card hq f₀ hf P W finish
  letI : Algebra S k₀ := ρ.toAlgebra
  have mem : c ∈ S := ext₁ c (Finset.mem_singleton_self c)
  obtain ⟨i,t,hi,ht,htq,tower,eq₂,eqV⟩ :=
    transport_preimage_common (residue O) (ResidueField.map α) k₀ sur D H H' red red' c _ rfl mem X X' eqX eqX'
  letI : Algebra k₀ (ResidueField O) := i.toAlgebra
  letI : Algebra k₀ D.toAffine.FunctionField := ((algebraMap (ResidueField O) D.toAffine.FunctionField).comp i).toAlgebra
  obtain ⟨towerK,hcK,_⟩ := transport_preimage_tower (residue O) (ResidueField.map α) k₀ i tower D.toAffine.FunctionField
  obtain ⟨ba,ea,da,cp,cd,ov,rd,graphs⟩ := small (l:=k₀) S X eqX hcK bd e d w m given
  obtain ⟨bb,eb,db,cp₂,cd₂,ov₂,rd₂,graphs₂⟩ := small₂ (l:=k₀) S X' eqX' hcK bd₂ e₂ d₂ w' m given₂
  obtain ⟨hb,he,hd⟩ := transport_preimage_reads X X' eq₂ x₃ y₃ (g bd) (g₂ bd₂) (f e) (f₂ e₂) (f d) (f₂ d₂)
    gb fe fd ba ea da bb eb db rd rd₂
  obtain ⟨mx₁,my₁,co₁⟩ := transport_vertical_chosen_coords hX m₀ w u (sq atlas u hu) mx my
  obtain ⟨mx₂,my₂,co₂⟩ := transport_vertical_chosen_coords hX' m₂ w' u' (sq' atlas' u' hu') mx' my'
  exact transport_reference_joint_descent (P:=P) O D B ψ rat ne 1 pull hpowψ _ c rfl α k₀ sur mem hq card
    R γ surγ kerγ redγ J₀ hf E a V ga r₀ sr₀ spec₀ comm₀ A w hpow H gen red
    E' a' V' ga' r₂ sr₂ spec₂ comm₂ A' w' hpow' H' gen' red'
    X X' eqX eqX' hj ba ea da cp cd m ov bb eb db cp₂ cd₂ m ov₂ hb.symm he.symm hd.symm
    (transportVerticalCastMap hX m₀) u₁ mx₁ my₁ co₁ graphs
    (transportVerticalCastMap hX' m₂) u₁' mx₂ my₂ co₂ graphs₂ finish
#print axioms transport_lift_comparison_actual
end Q484.Crystal
