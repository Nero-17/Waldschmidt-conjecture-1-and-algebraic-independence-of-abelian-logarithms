import Q484.Katz.Entry77FullCost
open Q484.General Q484.Upper Q484.Stopping
open Q484.Signed.Direct Q484.HeightGrid Q484.Local
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Height.ComplexFactor MvPolynomial
namespace Q484.Katz
open Q484.JointCrystal Q484.Height IsLocalRing WeierstrassCurve
open scoped Classical
open Q484.Crystal Q484.CrystalFull Q484.Smooth MvPowerSeries Matrix
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

attribute [local instance] primeFact weierstrassAction
def Entry77FullWindow {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (index : Fin d ≃ Letter Unit) (fixedCols : Fin 2 → F)
    (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels F)
    (ℓ : ℕ) : Prop :=
    let φ := algebraMap F K
    ∃ C T : ℝ, 1 ≤ C ∧ 0 ≤ T ∧
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ¬ ℓ ∣ n →
    ∀ (I : Type) (source : I → MvPolynomial Entry77Vars F) (J₀ Dmax bits : ℕ)
      (P height : ℝ) (τ : F →+* ℂ) (imag : F), τ imag = Complex.I →
    0 ≤ P → 0 ≤ height →
    (∀ j, (source j).totalDegree ≤ Dmax) →
    (∀ j m, ∃ a b : ℤ, (2:F)^bits * (source j).coeff m = (a:F) + (b:F)*imag) →
    (∀ (ψ : F →+* ℂ) j m, ‖ψ ((source j).coeff m)‖ ≤ Real.exp height) →
    ∃ H : ℕ, (H:ℝ) ≤ C*(1+P+bits+J₀+Dmax) ∧
    ∀ [Algebra F ℂ] (Ω : Type) [Field Ω] [Algebra F Ω] [DecidableEq Ω]
      [Algebra Ω ℂ] [IsScalarTower F Ω ℂ] [IsGalois F Ω]
      (betti : ∀ i : Option Unit, CurveBetti (markedShort ((i.elim E₀ (fun _ => E₁)).c₄/12)
        ((i.elim E₀ (fun _ => E₁)).c₆/216)) Ω)
      (M : IntermediateField F Ω) [Normal F M] [NumberField M] [DecidableEq M]
      (ρ' : (M ≃ₐ[F] M) →* CoordinateAut (Q484.CrystalFull.Letter Unit) n)
      (decode : ∀ (g : Ω ≃ₐ[F] Ω) x i t, manyNodeDecode betti n (ρ' (g.restrictNormal M) x) i t =
        torsionTranslate n g (manyNodeDecode betti n x i t))
    (S : Type) (σ : S → M →+* K)
    (compat : ∀ s, (σ s).comp (algebraMap F M) = φ)
    (v : Multiplicative (Fin (d+1) → ZMod n) → Values (F:=M) Entry77Labels)
    (ok : Multiplicative (Fin (d+1) → ZMod n) → Prop)
    (valid : ∀ x : Multiplicative (Fin (d+1) → ZMod n), x.toAdd ∉ entry77GridSmall index n → ok x) (Y : ∀ i, Entry77Labels i → F)
    (a₀ : Entry77GridReadout F M E₀) (a₁ : Entry77GridReadout F M E₁)
    (grid₁ : ∀ x : Multiplicative (Fin (d+1) → ZMod n), x.toAdd ∉ entry77GridSmall index n →
      GridManyValues (algebraMap M ℂ) (v x) (periodForms (manyPairIndex index) (manyPairPeriod index a₀.frame (fun _ => a₁.frame))
        (fun _ => false)) (entry77GridReadoutCharts a₀ a₁) (entry77GridArg x))
    (B' z : ℕ) (hB' : 1 ≤ B') (hz : 0 < z)
    (hx : ∀ (σ : M →+* ℂ) y, ‖σ (v y).X‖ ≤ (B':ℝ))
    (hw : ∀ (σ : M →+* ℂ) y i, ‖σ ((v y).W i)‖ ≤ (B':ℝ))
    (hw' : ∀ (σ : M →+* ℂ) y i, ‖σ ((v y).W' i)‖ ≤ (B':ℝ))
    (hb : ∀ (σ : M →+* ℂ) y i, ‖σ ((v y).B i)‖ ≤ (B':ℝ))
    (hxI : ∀ y, IsIntegral ℤ ((z:M)*(v y).X))
    (hwI : ∀ y i, IsIntegral ℤ ((z:M)*(v y).W i))
    (hw'I : ∀ y i, IsIntegral ℤ ((z:M)*(v y).W' i))
    (hbI : ∀ y i, IsIntegral ℤ ((z:M)*(v y).B i)),
    ∃ (target : I → Multiplicative (Fin (d+1) → ZMod n) → (Fin (d+1) → ℕ) →
        MvPolynomial (Fin 2 × Fin 2) M) (archT costT : ℝ),
    costT ≤
      T*(1+(bits:ℝ)+height+(H:ℝ)+Dmax+J₀)*
        (1+Real.log (2+(H:ℝ)+Dmax+J₀)+Real.log z+Real.log B') ∧
    0 ≤ archT ∧
    (∀ u y k, (∑ i,k i) ≤ J₀ → (target u y k).totalDegree ≤ J₀) ∧
    (∀ (τ : M →+* ℂ) u y k, (∑ i,k i) ≤ J₀ → ∀ m, ‖τ ((target u y k).coeff m)‖ ≤ archT) ∧
    jointEnvelope (fun x => ∃ u y k, (∑ i,k i) ≤ J₀ ∧ ∃ m, (target u y k).coeff m = x)
      costT ∧
    ∀ (R : ℝ) (c' : ℕ), 2 ≤ R → 4 ≤ n → R^62 ≤ (n:ℝ) → (c':ℝ) ≤ R →
    ∃ shift : S → Equiv.Perm (Multiplicative (Fin (d+1) → ZMod n)),
    ∃ small : S → I → Finset (Multiplicative (Fin (d+1) → ZMod n)),
      (∀ s u, ((small s u).card : ℝ)*R^62 +
        (Fintype.card (Multiplicative (Fin (d+1) → ZMod n)) : ℝ)*c' ≤
        (Fintype.card (Multiplicative (Fin (d+1) → ZMod n)) : ℝ)*R^31) ∧
      ∀ s u x, x ∉ small s u → ∀ k, (∑ t, k t) ≤ J₀ →
    ‖σ s (jetAtPoint (denom Entry77Labels) (fun i => frameManyW (entry77GridG₂ fixedCols E₁) Y (a i)) source (point (ok x) (v x)) u k) -
      eval₂Hom (σ s) (fun ij => Bp ij.1 ij.2)
        (target u (shift s x) k)‖ ≤ (2:ℝ)^(-40*P)

theorem entry77FullWindow {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) [E₀.IsElliptic] [E₁.IsElliptic] (Bp : Matrix (Fin 2) (Fin 2) K)
    (index : Fin d ≃ Letter Unit) (fixedCols : Fin 2 → F)
    (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels F)
    [IsAlgClosed K] (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (ℓ : ℕ) [hlp : Fact ℓ.Prime] (hπ : ‖(ℓ:K)‖ = (ℓ:ℝ)⁻¹)
    (good : ‖algebraMap F K E₀.Δ‖ = 1)
    (ξ₀ : Fin 2 → Fin (d+1) → Fin 2 → K)
    (hξ : ∀ i j, ξ₀ i j = ![algebraMap F K ((a j).z (some (),i)),algebraMap F K ((a j).t (some (),i))])
    (frames : Entry77Frames (σ:=Fin (d+1)) ‖ξ₀‖ E₀ (fun _ : Unit => E₁) (fun _ => Bp)) :
    Entry77FullWindow E₀ E₁ Bp index fixedCols a ℓ := by
  have tail := entry77FullCost E₀ E₁ Bp index fixedCols a (ℓ:ℝ) lattice uniform ℓ hπ good (by exact_mod_cast hlp.out.one_lt) ξ₀ hξ frames
  unfold Entry77FullWindow
  intro φ
  unfold Entry77FullCost at tail
  obtain ⟨A',G,s,g,hA',hG,hs,hg,C₁,hC₁,u,hu,ρ,hr,hr',path,h,E,d₀,r₀,k,C₀,hd,hr₀,hC,W,L,C,hW,hw,hL,hl,hC',T,hT,e,ex,es,cs,dir,eqC,eqD,run⟩ := tail
  refine ⟨C,T,hC',hT,?_⟩
  intro n _ hn prime
  obtain ⟨v₀,v₁,B₀,B₁,law₀,law₁,fix,card,get⟩ := run n hn prime
  intro I source J₀ Dmax bits P height τ imag hi hP ht hdeg hden hall
  obtain ⟨bh,poly,deg,intg,mass,readout⟩ :=
    get I source J₀ Dmax bits P height τ imag hi hP ht hdeg hden hall
  refine ⟨_,bh,?_⟩
  intro iF Ω _ _ _ _ _ _ betti M _ _ dm ρ' decode S σ compat v ok valid Y a₀ a₁ grid₁
    B' z hB' hz hx hw'₀ hw'₁ hbx hxI hwI hw'I hbI
  obtain ⟨prices,perm⟩ := readout Ω betti M ρ' decode S σ compat v ok valid Y a₀ a₁ grid₁
    B' z hB' hz hx hw'₀ hw'₁ hbx hxI hwI hw'I hbI
  obtain ⟨bound,pos,degree,coeffs,envelope⟩ := prices
  exact ⟨_,_,_,bound,pos,degree,coeffs,envelope,perm⟩
#print axioms entry77FullWindow
end Q484.Katz
