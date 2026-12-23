import U16_pair
import Q484.SignedDirection.Rational
import Q484.SignedFull.MordellIndex

namespace Q484.Signed
open Module Q484.Height
open scoped Matrix Classical TensorProduct
noncomputable section

variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem u16MordellRegulatorRows
    {L W : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    [AddCommGroup W] [Module L W]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (incl : ℚ_[p] →ₐ[ℚ] L) (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]}
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (hrank : 0 < finrank ℤ Wq.Point)
    (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    (A B C D : ℚ_[p]) (ht : A + D = (a : ℚ_[p]) / p)
    (hd : A * D - B * C = 1 / (p : ℚ_[p]))
    (F : Module.End L W) (ω η : W)
    (hω : F ω = incl A • ω + incl B • η)
    (hη : F η = incl C • ω + incl D • η)
    (basis : W ≃ₗ[L] (Fin 2 → L)) (bω : basis ω = ![1,0]) (bη : basis η = ![0,1])
    (α β : L) (hs : α + β = (a : L)) (hm : α * β = (p : L))
    (d₀ : ℚ_[p]) (hd₀ : d₀ ≠ 0)
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = incl d₀) (pηω : pair η ω = -incl d₀)
    (reg : W)
    (raw : regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair
      ((mordell_basis Wq.Point base points lifted).choose.map (Submodule.topEquiv).symm)
      reg ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : L)) :
    let m := (Submodule.span ℤ (Set.range points)).toAddSubgroup.index
    let d := incl d₀
    let P := fun i => points (finCongr (mordell_finrank Wq.Point) i)
    let logs := fun i => incl (q (P i))
    let H := Matrix.of fun i j => incl (heightPolar height (P i) (P j))
    let M := signedMatrix (p : ℚ_[p]) (a : ℚ_[p])
    let c := fun i => signedSlope A B (M i 0) (M i 1)
    let R := fun i => ((-2 / d) • (H + incl (c i) • Matrix.vecMulVec logs logs)).det /
      (m : L)^2
    m ≠ 0 ∧ (m : L) ≠ 0 ∧ d ≠ 0 ∧ B ≠ 0 ∧ α ≠ β ∧ c 0 ≠ c 1 ∧
    ∃ x y : L, reg = x • ω + y • F ω ∧
      ∀ i, (∃ t : ℤ_[p], IsUnit t ∧ (t : ℚ_[p]) = M i 0) ∧
        pair ω (η + incl (c i) • ω) ≠ 0 ∧
        pair reg (η + incl (c i) • ω) / pair ω (η + incl (c i) • ω) = R i ∧
        incl (M i 0) * x + incl (M i 1) * y = incl (M i 0) * R i := by
  intro m d P logs H M c R
  have mn : m ≠ 0 := (mordell_index Wq.Point base points lifted).2.trans_ne
    (mordell_torsion_ne Wq.Point)
  have dn : d ≠ 0 := (map_ne_zero_iff _ incl.injective).mpr hd₀
  letI : Algebra ℚ_[p] L := incl.toRingHom.toAlgebra
  have rk : 0 < finrank ℚ MW := by rw [mordell_finrank]; exact hrank
  letI : Nonempty (Fin (finrank ℚ MW)) := ⟨⟨0,rk⟩⟩
  let b : Basis (Fin (finrank ℚ MW)) ℚ (⊤ : Submodule ℚ MW) :=
    (mordell_basis Wq.Point base points lifted).choose.map (Submodule.topEquiv).symm
  let Q := mordellLog q incl
  let T := mordellHeight hhgt incl
  have sym := mordellHeight_symm hhgt incl
  have cast : algebraMap ℚ_[p] L (m : ℚ_[p]) = (m : L) := map_natCast _ _
  have pr : regulatorPairing Q T ω η pair b reg (algebraMap ℚ_[p] L (m : ℚ_[p])) := by
    rw [cast]
    exact raw
  obtain ⟨bn,ab,_,_,_,_,sep,units,_,rows⟩ :=
    u16Pair hp a ha A B C D ht hd F ω η hω hη basis bω bη α β hs hm
      Q T sym b (m : ℚ_[p]) d₀ hd₀ pair pω pη pωη pηω
  obtain ⟨x,y,coord,normalized,row⟩ := rows reg pr
  let q₀ := fun i => Q (b i)
  let H₀ : Sym2 (Fin (finrank ℚ MW)) → L :=
    Sym2.lift ⟨fun i j => T (b i) (b j),fun _ _ => sym _ _⟩
  have eqQ : q₀ = logs := funext (mordellLog_basis q incl base points lifted)
  have eqH : (Matrix.of fun i j => H₀ s(i,j)) = H := by
    ext i j
    exact mordellHeight_basis hhgt incl base points lifted i j
  refine ⟨mn,Nat.cast_ne_zero.mpr mn,dn,bn,ab,sep,x,y,coord,?_⟩
  intro i
  have det : signedRegulator q₀ H₀
      ((-2/d₀)^Fintype.card (Fin (finrank ℚ MW))/(m : ℚ_[p])^2) (c i) = R i := by
    rw [signedRegulator_det,eqH,eqQ,cast,map_div₀,map_neg,map_ofNat] <;> rfl
  obtain ⟨ne,_,_,formula,value⟩ := normalized (c i)
  exact ⟨units i,ne,formula.trans (value.trans det),
    (row i).trans (congrArg (fun z => incl (M i 0) * z) det)⟩

#print axioms u16MordellRegulatorRows
end
end Q484.Signed
