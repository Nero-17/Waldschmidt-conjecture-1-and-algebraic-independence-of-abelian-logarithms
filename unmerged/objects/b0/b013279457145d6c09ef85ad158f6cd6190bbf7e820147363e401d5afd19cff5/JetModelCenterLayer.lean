import Q484.CrystalFull.JetModelReduceCount
import Q484.CrystalFull.JetModelAlgebraicLayer
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
variable {σ I : Type*} {K F : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2500000 in
open scoped Classical in
theorem jetModelCenterLayer [IsAlgClosed K] (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (ℓ : ℕ) [CharP (ResidueField (PowerSeries R)) ℓ]
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (hp : ℓ.Prime) (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
    (eqC : φ ∘ C = R.subtype ∘ c) (eqD : φ ∘ D = R.subtype ∘ d₀)
    [((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic]
    (ρ p N : ℝ) (a v : Fin 5 → K)
    (P Z : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (radius : ρ < 1)
    (count : ∀ d : ℕ, ¬ ℓ ∣ d → Nat.card {T :
      ((jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))).toAffine.Point //
        d • T = 0} = d^2)
    (test : ∀ (k : Type) [Field k] [DecidableEq k], ∀ (W : WeierstrassCurve k)
      [W.IsElliptic] (n : ℕ), (n:k) ≠ 0 → JetModelDivisionTest W n)
    (geo : JetModelGeometry (σ:=σ) (I:=I) φ R c d₀ C D ρ p N a v P Z) :
    JetModelAlgebraicLayer (σ:=σ) (I:=I) φ R ℓ c d₀ C D ρ p N a v P Z := by
  unfold JetModelAlgebraicLayer
  intro J₀ A B Ω ι E
  letI := jetModelHensel R
  letI := jetModelFrac_charZero K
  letI : E.IsElliptic := jetModelGeneric_good φ R.subtype c d₀ C D eqC eqD ι
  obtain ⟨L,t⟩ := geo
  refine ⟨L,?_⟩
  intro u hu
  obtain ⟨ev,ex,es,tt⟩ := t u hu
  refine ⟨ev,ex,es,?_⟩
  intro E₀ E₁ J' W π n hn prime r₀ hr₀ r₁ hr₁ r hr 
  letI : J'.IsElliptic := jetModelLabel_good c d₀
  letI := jetModelSpecialClosed R mem
  letI : W.IsElliptic := by unfold W; infer_instance
  obtain ⟨χ,hχ,comm,localUnit,comm₀⟩ := jetModelEvaluation R mem (φ u) (hu.trans radius) ev ex es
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
  have source : E = J'.map (ι.toRingHom.comp (PowerSeries.map R.subtype)) :=
    (jetModelGeneric_map φ R.subtype c d₀ C D eqC eqD ι).symm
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
  have inj := jetModelLabel_inj R.subtype (fun _ _ h => Subtype.ext h)
  have add₁ := jetModelBoundSpecial W J' _ inj PowerSeries.constantCoeff R.subtype π comm₀
    E E₀ source cu rfl r₀ hr₀ r₁ hr₁ posL (card level good) (bd _ E₀) add₀ lift
  have add := jetModelBoundSpecial W J' _ inj χ R.subtype π comm
    E E₁ source cv rfl r₀ hr₀ r hr posL (card level good) (bd _ E₁) add₀ lift
  have size := counts (n*m) dvd
  obtain ⟨e,v₀,v₁,he,hv₀,hv₁,law⟩ := tt n m hn odd large cop
    (counts m (dvd_trans (dvd_mul_left m n) dvd)) un size r₀ hr₀ r₁ hr₁ r hr unit ce
    (card level good) add₀ add₁ add small' dvd
  have pos := Nat.mul_pos hn (lt_trans Nat.zero_lt_one large)
  obtain ⟨b,hb⟩ := jetModelSlope_algebraic W E e pos size
  obtain ⟨b₀,h₀⟩ := jetModelSlope_algebraic W E₀ v₀ pos size
  obtain ⟨b₁,h₁⟩ := jetModelSlope_algebraic W E₁ v₁ pos size
  have d : n ∣ n*m := dvd_mul_right n m
  refine ⟨jetLabelDown e d,jetLabelDown v₀ d,jetLabelDown v₁ d,jetLabelDown_spec e d he,
    jetLabelDown_spec v₀ d hv₀,jetLabelDown_spec v₁ d hv₁,b,b₀,b₁,
    jetModelLayerSlope W E e d b hb,jetModelLayerSlope W E₀ v₀ d b₀ h₀,
    jetModelLayerSlope W E₁ v₁ d b₁ h₁,?_⟩
  intro T ht nt J H w hj f ξ hξ
  have c₀ : (fun j => jetLabelPoint (jetLabelDown v₀ d) (T j)) =
      (fun j => jetLabelPoint v₀ (T j)) := funext fun j => jetModelLayerPoint W E₀ v₀ d _ (ht j)
  have c₁ : (fun j => jetLabelPoint (jetLabelDown v₁ d) (T j)) =
      (fun j => jetLabelPoint v₁ (T j)) := funext fun j => jetModelLayerPoint W E₁ v₁ d _ (ht j)
  rw [c₀,c₁]
  exact law b hb b₀ b₁ h₀ h₁ T ht nt J H w hj f ξ hξ

end Q484.CrystalFull




