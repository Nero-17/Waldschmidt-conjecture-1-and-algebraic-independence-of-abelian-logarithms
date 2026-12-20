import Q484.CrystalFull.JetModelCenterOfPeriods
import Q484.Crystal.TraceResidueMap
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
variable {σ I : Type*} {K F : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5000000 in
open scoped Classical in
theorem jetModelRealMark [IsAlgClosed K] (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (ℓ : ℕ) [CharP (ResidueField (PowerSeries R)) ℓ]
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (hp : ℓ.Prime) (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
    (eqC : φ ∘ C = R.subtype ∘ c) (eqD : φ ∘ D = R.subtype ∘ d₀)
    [((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic]
    (count : ∀ d : ℕ, ¬ ℓ ∣ d → Nat.card {T :
      ((jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))).toAffine.Point //
        d • T = 0} = d^2)
    (u : F) (hu : ‖φ u‖ < 1) (ev : PowerSeries R →+* K) (ex : ev PowerSeries.X = φ u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s))
    (n : ℕ) (hn : 0 < n) (prime : ¬ ℓ ∣ n) :
    let J₀ := jetModelFive c d₀
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let Ω := FractionRing (PowerSeries K)
    let ι := jetModelFracι K
    let E := (jetModelFive C D).map
      ((Polynomial.aeval (ι PowerSeries.X) : Polynomial K →ₐ[K] Ω).toRingHom.comp (Polynomial.mapRingHom φ))
    let E₀ := (jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let E₁ := (jetModelFive C D).map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    let J' := J₀.map (Polynomial.aeval (PowerSeries.X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom
    let W := J'.map (residue (PowerSeries R))
    let π := (residue (PowerSeries R)).comp (PowerSeries.C : R →+* PowerSeries R)
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₃
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.b₂
    ∀ h : (A^3-27*B^2).eval 0 ≠ 0,
    ∃ (m : ℕ) (v₀ : killedBy n E₀.toAffine.Point ≃+ killedBy n W.toAffine.Point)
      (v₁ : killedBy n E₁.toAffine.Point ≃+ killedBy n W.toAffine.Point)
      (B₀ B₁ : W.toAffine.Point → K),
    JetModelSlopeLaw W E₀ v₀ B₀ ∧ JetModelSlopeLaw W E₁ v₁ B₁ ∧
    ∀ T : W.toAffine.Point, n • T = 0 → T ≠ 0 →
    ∃ x y d : PowerSeries R,
    (let z := jetLongNumerator a₁ a₃ b₂ x y d
     let a := jetStandardBase (σ:=σ) φ A B h
     Nonempty (JetMarkedSection K Ω (killedBy (n*m) W.toAffine.Point)
       (jetLongSeries R.subtype (z 0)) (jetLongSeries R.subtype (z 1))
       (jetLongSeries R.subtype (z 2)) a.c a.B a.α a.β)) ∧
    R.subtype (PowerSeries.constantCoeff x) = affineCoords E₀.toAffine (jetLabelPoint v₀ T) false ∧
    R.subtype (PowerSeries.constantCoeff y) = affineCoords E₀.toAffine (jetLabelPoint v₀ T) true ∧
    R.subtype (PowerSeries.constantCoeff d) = B₀ T-E₀.a₁/2 ∧
    ev x = affineCoords E₁.toAffine (jetLabelPoint v₁ T) false ∧
    ev y = affineCoords E₁.toAffine (jetLabelPoint v₁ T) true ∧ ev d = B₁ T-E₁.a₁/2 := by
  intro J₀ A B Ω ι E E₀ E₁ J' W π a₁ a₃ b₂ h
  letI := jetModelFrac_charZero K
  letI := jetModelHensel R
  letI : E.IsElliptic := jetModelGeneric_good φ R.subtype c d₀ C D eqC eqD ι
  have test : ∀ (k : Type) [Field k] [DecidableEq k], ∀ (W : WeierstrassCurve k)
      [W.IsElliptic] (n : ℕ), (n:k) ≠ 0 → JetModelDivisionTest W n :=
    fun _ _ _ W _ n _ => jetModelJin W n
  letI : J'.IsElliptic := jetModelLabel_good c d₀
  letI := jetModelSpecialClosed R mem
  letI : W.IsElliptic := by unfold W; infer_instance
  obtain ⟨χ,hχ,comm,localUnit,comm₀⟩ := jetModelEvaluation R mem (φ u) hu ev ex es
  letI : IsLocalHom π := ⟨fun a ha => localUnit a ha.ne_zero⟩
  have cu : E₀ = J'.map (R.subtype.comp PowerSeries.constantCoeff) :=
    jetModelLabel_fiber φ R.subtype c d₀ C D eqC eqD 0 _ (jetModelSeriesEval_center R.subtype)
  have cv : E₁ = J'.map (R.subtype.comp χ) := by
    rw [show R.subtype.comp χ = ev from RingHom.ext hχ]
    exact jetModelLabel_fiber φ R.subtype c d₀ C D eqC eqD (φ u) _ (jetModelSeriesEval R.subtype (φ u) ev ex es)
  letI : E₀.IsElliptic := by rw [cu]; infer_instance
  letI : E₁.IsElliptic := by rw [cv]; infer_instance
  let V : ValuationSubring K :=
    { R with
      mem_or_inv_mem' := by
        intro x
        change x ∈ R ∨ x⁻¹ ∈ R
        rw [mem,mem,norm_inv]
        exact (le_total ‖x‖ 1).imp_right (fun h => inv_le_one_of_one_le₀ h) }
  let M := J'.map (PowerSeries.constantCoeff : PowerSeries R →+* R)
  have eqW : W = M.map π := by
    unfold M
    rw [WeierstrassCurve.map_map,show π.comp PowerSeries.constantCoeff = residue (PowerSeries R) from RingHom.ext comm₀]
  letI : (M.map π).IsElliptic := eqW ▸ (inferInstance : W.IsElliptic)
  have source : E = J'.map (ι.toRingHom.comp (PowerSeries.map R.subtype)) :=
    (jetModelGeneric_map φ R.subtype c d₀ C D eqC eqD ι).symm
  have inj := jetModelLabel_inj R.subtype (fun _ _ h => Subtype.ext h)
  have red₀ : ∃ r₀, TracePointResidue (ι.toRingHom.comp (PowerSeries.map R.subtype))
      (residue (PowerSeries R)) E W r₀ := by
    rw [source]
    exact (trace_residue_exists_unique _ _ inj J').exists
  have red (Y : WeierstrassCurve K) (ψ : PowerSeries R →+* R)
      (eq : Y = J'.map (R.subtype.comp ψ)) (comm : ∀ a, π (ψ a) = residue (PowerSeries R) a) :
      ∃ r, TracePointResidue R.subtype π Y W r := by
    have a : Y = (J'.map ψ).map R.subtype := by rw [WeierstrassCurve.map_map,eq]
    have z : W = (J'.map ψ).map π := by rw [WeierstrassCurve.map_map,show π.comp ψ = residue (PowerSeries R) from RingHom.ext comm]; rfl
    rw [a,z]
    exact (trace_residue_exists_unique _ _ (fun _ _ h => Subtype.ext h) (J'.map ψ)).exists
  obtain ⟨r₀,hr₀⟩ := red₀
  obtain ⟨r₁,hr₁⟩ := red E₀ PowerSeries.constantCoeff cu comm₀
  obtain ⟨r,hr⟩ := red E₁ χ cv comm
  have card (d : ℕ) (good : ¬ ℓ ∣ d) :
      Nat.card {T : W.toAffine.Point // d • T = 0} = d^2 :=
    by
      have hn : IsUnit (d:PowerSeries R) := residue_prime_to_isUnit good
      have hu : IsUnit (d:R) := by simpa using hn.map PowerSeries.constantCoeff
      exact jetModelReduceCount (A:=↥V) M π E₀ W
        (by change E₀ = M.map R.subtype; unfold M; rw [WeierstrassCurve.map_map]; exact cu)
        eqW r₁ hr₁ d hu (count d good)
        (test _ E₀ d (by simpa using (hu.map R.subtype).ne_zero)) (test _ W)
  obtain ⟨m,_,_,_,odd,large,cop,level,_,dvd,good,unit,un,small⟩ :=
    jetModelSmall R hp hn prime
  have counts (d : ℕ) (hd : d ∣ level) := card d (fun h => good (dvd_trans h hd))
  have small' := jetModelSmall_card small counts
  have posL : 0 < level := Nat.pos_of_ne_zero (fun h => good (h.symm ▸ dvd_zero ℓ))
  have chart : JetModelSourceCharts (ι.toRingHom.comp (PowerSeries.map R.subtype)) E W level := by
    rw [source]
    exact jetModelHenselCharts J' _ level unit counts
      (test _ W level (by simpa only [map_natCast] using (unit.map (residue (PowerSeries R))).ne_zero))
      (test _ _ level (by simpa only [map_natCast] using
        (unit.map (ι.toRingHom.comp (PowerSeries.map R.subtype))).ne_zero))
  have bd (M : Type) [Field M] [DecidableEq M] [CharZero M] (V : WeierstrassCurve M) [V.IsElliptic] :=
    jetModelDivisionBound V level (by exact_mod_cast posL.ne') (test M V)
  have lift := jetModelSourceLift _ E W level r₀ hr₀ chart
  obtain ⟨ce,add₀⟩ := jetModelBoundAdd J' _ (residue (PowerSeries R)) E W source rfl
    r₀ hr₀ posL (card level good) (bd _ E) lift
  have add₁ := jetModelBoundSpecial W J' _ inj PowerSeries.constantCoeff R.subtype π comm₀
    E E₀ source cu rfl r₀ hr₀ r₁ hr₁ posL (card level good) (bd _ E₀) add₀ lift
  have add := jetModelBoundSpecial W J' _ inj χ R.subtype π comm
    E E₁ source cv rfl r₀ hr₀ r hr posL (card level good) (bd _ E₁) add₀ lift
  have size := counts (n*m) dvd
  obtain ⟨e,v₀,v₁,he,hv₀,hv₁,x,y,xy⟩ := jetModelLabelGeneric φ R.subtype (fun _ _ h => Subtype.ext h)
    c d₀ C D eqC eqD (φ u) ev ex es PowerSeries.constantCoeff χ R.subtype π rfl
    (RingHom.ext hχ) comm₀ comm localUnit r₀ hr₀ r₁ hr₁ r hr unit ce (card level good)
    add₀ add₁ add small' dvd
  have pos := Nat.mul_pos hn (lt_trans Nat.zero_lt_one large)
  obtain ⟨b,hb⟩ := jetModelSlope_algebraic W E e pos size
  obtain ⟨b₀,h₀⟩ := jetModelSlope_algebraic W E₀ v₀ pos size
  obtain ⟨b₁,h₁⟩ := jetModelSlope_algebraic W E₁ v₁ pos size
  have d : n ∣ n*m := dvd_mul_right n m
  obtain ⟨z,hz⟩ := jetModelSlope_both W (n*m) un size
    (ι.toRingHom.comp (PowerSeries.map R.subtype)) inj E e b hb x y
    (R.subtype.comp PowerSeries.constantCoeff) ev E₀ E₁ v₀ v₁ b₀ b₁ h₀ h₁ xy
  refine ⟨m,jetLabelDown v₀ d,jetLabelDown v₁ d,b₀,b₁,
    jetModelLayerSlope W E₀ v₀ d b₀ h₀,jetModelLayerSlope W E₁ v₁ d b₁ h₁,?_⟩
  intro T ht nt
  have hT : (n*m) • T = 0 := by rw [mul_nsmul,ht,nsmul_zero]
  obtain ⟨hx,hy,_,_,x₀,y₀,x₁,y₁⟩ := xy T hT nt
  obtain ⟨hd,z₀,z₁⟩ := hz T hT nt
  rw [jetModelLayerPoint W E₀ v₀ d _ ht,jetModelLayerPoint W E₁ v₁ d _ ht]
  refine ⟨x T,y T,z T,?_,x₀,y₀,z₀,x₁,y₁,z₁⟩
  obtain ⟨hA,hB,ha₁,ha₃,hb₂⟩ := jetModelGeneric φ R.subtype c d₀ C D eqC eqD ι
  exact jetSection_long_source (σ:=σ) φ A B h (jetPowerFraction K) ι (jetModelFrac_inj K)
    (jetModelFrac_diff K) W E hA hB n m hn odd large cop (counts m (dvd_trans (dvd_mul_left m n) dvd))
    e r₀ he b hb T ht nt R.subtype a₁ a₃ b₂ (x T) (y T) (z T) ha₁ ha₃ hb₂ hx hy hd
end Q484.CrystalFull
