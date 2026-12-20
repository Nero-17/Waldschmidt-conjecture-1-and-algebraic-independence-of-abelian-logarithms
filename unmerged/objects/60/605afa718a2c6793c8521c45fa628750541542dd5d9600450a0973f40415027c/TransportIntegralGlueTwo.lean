import Q484.CrystalFull.TransportIntegralGluePower
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 6000
variable {K F : Type*} [NormedField K] [IsUltrametricDist K] [Field F] [CharZero F]
    [DecidableEq F] [IsAlgClosed F] [Infinite F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    [IsLocalHom α] (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    {E : WeierstrassCurve F} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    {D : WeierstrassCurve (ResidueField O)} [D.IsElliptic]
    (W : WeierstrassCurve O) (ge : W.map (algebraMap O F) = E) (gd : W.map (residue O) = D)
    (a : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool F) (g : represents E T a)
    (rat : TraceRationalMap β) (ne : β ≠ 0)
    (red : E.toAffine.Point →+ D.toAffine.Point) (surj : Function.Surjective red)
    (spec : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red)
    (comm : ∀ n : ℕ, ∀ z, red ((a^n) z) = (β^n) (red z))
    (n : ℕ) (A : TraceAtlas E.toAffine)
    (p : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField) (hp : tracePullEval A (a^n) p)
    {E' : WeierstrassCurve F} [E'.IsElliptic] [DecidableEq E'.toAffine.FunctionField]
    {D' : WeierstrassCurve (ResidueField O)} [D'.IsElliptic]
    (W' : WeierstrassCurve O) (ge' : W'.map (algebraMap O F) = E') (gd' : W'.map (residue O) = D')
    (a' : AddMonoid.End E'.toAffine.Point) (β' : AddMonoid.End D'.toAffine.Point)
    (T' : Bool × Bool → MvPolynomial Bool F) (g' : represents E' T' a')
    (rat' : TraceRationalMap β') (ne' : β' ≠ 0)
    (red' : E'.toAffine.Point →+ D'.toAffine.Point) (surj' : Function.Surjective red')
    (spec' : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E' D' red')
    (comm' : ∀ n' : ℕ, ∀ z, red' ((a'^n') z) = (β'^n') (red' z))
    (n' : ℕ) (A' : TraceAtlas E'.toAffine)
    (p' : E'.toAffine.FunctionField →ₐ[F] E'.toAffine.FunctionField) (hp' : tracePullEval A' (a'^n') p')

include hvα ge gd hp g rat ne surj spec comm ge' gd' hp' g' rat' ne' surj' spec' comm' in
theorem transport_integral_glue_two (l : ℕ) [Fact l.Prime] [CharP (ResidueField O) l] :
    ∃ bad : Set (ResidueField O), bad.Finite ∧ ∀ z ∉ bad, ∃ c : O, residue O c = z ∧
      (letI : Algebra O E.toAffine.FunctionField := ((algebraMap F E.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
    let x := traceGenericX E.toAffine
    let y := traceGenericY E.toAffine - algebraMap F E.toAffine.FunctionField (c:F)
    let R := Algebra.adjoin O ({x,y} : Set E.toAffine.FunctionField)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set E.toAffine.FunctionField)
    let t : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
    ∃ (d e : R) (v : S), d+t*e = 1 ∧ d.val*p x ∈ R ∧ d.val*p y ∈ R ∧
      e.val*(p x/p y) ∈ R ∧ e.val*(p y)⁻¹ ∈ R ∧
      (1+v.val*y⁻¹)*(p x/p y) ∈ S ∧ (1+v.val*y⁻¹)*(p y)⁻¹ ∈ S) ∧
      (letI : Algebra O E'.toAffine.FunctionField := ((algebraMap F E'.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
    let x := traceGenericX E'.toAffine
    let y := traceGenericY E'.toAffine - algebraMap F E'.toAffine.FunctionField (c:F)
    let R := Algebra.adjoin O ({x,y} : Set E'.toAffine.FunctionField)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set E'.toAffine.FunctionField)
    let t : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
    ∃ (d e : R) (v : S), d+t*e = 1 ∧ d.val*p' x ∈ R ∧ d.val*p' y ∈ R ∧
      e.val*(p' x/p' y) ∈ R ∧ e.val*(p' y)⁻¹ ∈ R ∧
      (1+v.val*y⁻¹)*(p' x/p' y) ∈ S ∧ (1+v.val*y⁻¹)*(p' y)⁻¹ ∈ S) := by
  haveI : IsAlgClosed (ResidueField O) := trace_residue_closed O
  obtain ⟨U,gen,sp⟩ := (transport_vertical_marked O E D a β T g rat ne red surj spec comm).2 n
  obtain ⟨U',gen',sp'⟩ := (transport_vertical_marked O E' D' a' β' T' g' rat' ne' red' surj' spec' comm').2 n'
  letI := finite_kernel_of_graph gen
  letI := finite_kernel_of_graph sp
  letI := finite_kernel_of_graph gen'
  letI := finite_kernel_of_graph sp'
  have bad := (Set.finite_range (fun P : (β^n).ker => affineCoords D.toAffine P.val true)).union
    (Set.finite_range (fun P : (β'^n').ker => affineCoords D'.toAffine P.val true))
  refine ⟨_,bad,fun z hz => ?_⟩
  obtain ⟨b,hb⟩ := residue_surjective (R:=↥O) z
  have nz : (l:O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  have fi : Function.Injective (fun r : O => ((b+(l:O)*r:O):F)) :=
    fun _ _ e => mul_left_cancel₀ nz (add_left_cancel (Subtype.ext e))
  have fin := ((Set.finite_range (fun P : (a^n).ker => affineCoords E.toAffine P.val true)).union
    (Set.finite_range (fun P : (a'^n').ker => affineCoords E'.toAffine P.val true))).preimage fi.injOn
  obtain ⟨r,hr⟩ := fin.exists_notMem
  let c := b+(l:O)*r
  have hc : residue O c = z := by
    unfold c
    rw [map_add,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,add_zero,hb]
  refine ⟨c,hc,transport_integral_glue_power O ι α hvα W ge gd a β T g rat ne red surj spec comm n A p hp c
    ?_ ?_,transport_integral_glue_power O ι α hvα W' ge' gd' a' β' T' g' rat' ne' red' surj' spec' comm' n' A' p' hp' c ?_ ?_⟩
  · exact fun P _ h => sub_ne_zero.mpr (fun e => hr (Or.inl ⟨⟨P,h⟩,e⟩))
  · rw [hc]
    exact fun P _ h => sub_ne_zero.mpr (fun e => hz (Or.inl ⟨⟨P,h⟩,e⟩))
  · exact fun P _ h => sub_ne_zero.mpr (fun e => hr (Or.inr ⟨⟨P,h⟩,e⟩))
  · rw [hc]
    exact fun P _ h => sub_ne_zero.mpr (fun e => hz (Or.inr ⟨⟨P,h⟩,e⟩))
#print axioms transport_integral_glue_two
end Q484.Crystal
