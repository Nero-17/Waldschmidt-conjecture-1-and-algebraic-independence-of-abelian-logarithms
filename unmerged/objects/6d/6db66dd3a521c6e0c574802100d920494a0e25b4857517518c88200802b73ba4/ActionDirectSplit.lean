import Q484.Height.ColumnConcrete
import Q484.Height.ColumnDescend
import Q484.Height.ColumnFixed
import Q484.Height.ColumnGrading
namespace Q484.Height
open Q484.Readout Q484.Crystal Q484.Stopping Q484.Upper

variable {E A G Γ I : Type} [AddCommGroup E] [AddCommGroup A]
  [Group G] [Group Γ] [DistribMulAction G E] [DistribMulAction Γ A]
  [LinearOrder I] [Fintype I] {p N : ℕ}

variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [Fact p.Prime] [NeZero N]

theorem direct_split_column_image {Y Z : Type} [AddCommGroup Y] [DistribMulAction G Y]
    [AddCommGroup Z] [DistribMulAction Γ Z]
    (h : p ∣ N) (β : killedBy N Y ≃+ ZMod N × ZMod N)
    (n : ℤ) (j : E →+ A) (P : E) (R : A) (hr : j P = R)
    (fixed : ∀ g : G, g • P = P) (base : ∀ g : Γ, g • R = R)
    (restrict : Γ → G) (comm : ∀ γ y, j (restrict γ • y) = γ • j y)
    (e : ZMod p) (Q : E) (hQ : N • Q = P)
    (b : killedBy N E ≃+ TorsionCoords I N)
    (hj : Function.Injective j)
    (onto : Function.Surjective (torsionProjection N j))
    (div : Function.Surjective (fun a : A => (N/p) • a))
    (j₀ : Y →+ Z) (hj₀ : Function.Injective j₀)
    (comm₀ : ∀ γ y, j₀ (restrict γ • y) = γ • j₀ y)
    (fix : ∀ (γ : Γ) (z : Z), p • z = 0 → γ • z = z)
    (q₀ : A) (hq₀ : p • q₀ = R) (d₀ : killedBy p A ≃+ TorsionCoords I p)
    (ab : ∀ z, (d₀ (columnTorsion h j z)).1 =
      fun i => (ZMod.castHom h (ZMod p) ((b z).1 i).1, ZMod.castHom h (ZMod p) ((b z).1 i).2))
    (tor : ∀ z, (b z).1 = 0 → (d₀ (columnTorsion h j z)).2 =
      fun a => ZMod.castHom h (ZMod p) ((b z).2 a))
    (full : ∀ u c, ∃ γ : Γ, ∀ z, withPureCopies
      (markedInBasis p R base (mOneBasis p R q₀ hq₀ d₀)) γ z = heisenberg e (n : ZMod p) u c z)
    (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p) :
    ∃ g : G, ∀ m Y, columnSplit I p (reduceRepresentation h
      (columnProduct (columnLinear N P Q hQ fixed b) (pureRepresentation N β))
      g ((columnSplit I p).symm (m,Y))) = (mOneAct e (n : ZMod p) u c m,Y) := by
  have surj := columnTorsion_surjective h j onto div
  obtain ⟨d,hd⟩ := column_descend h j hj b surj
  obtain ⟨hb,ht⟩ := column_grading h j b d d₀ surj hd ab tor
  let q := (N/p) • j Q
  have hq : p • q = R := by
    unfold q
    rw [← mul_smul,Nat.mul_div_cancel' h,← map_nsmul,hQ,hr]
  obtain ⟨γ,hγ⟩ := same_marked_image p R base q₀ q hq₀ hq d₀ d hb ht e n full u c
  let σ := columnProduct (columnLinear N P Q hQ fixed b) (pureRepresentation N β)
  let basis := mOneBasis p R q hq d
  have hm := (pure_iff (markedInBasis p R base basis) γ e (n : ZMod p) u c).mp hγ
  have act (x) : columnEncode 1 P Q hQ b (σ (restrict γ) x) =
      markedTranslate N P fixed (restrict γ) (columnEncode 1 P Q hQ b x) := by
    apply (columnBasis N P Q hQ b).injective
    unfold σ
    rw [column_encode_one, columnProduct_fst, columnLinear_apply,
      ← column_encode_one N P Q hQ b x]
    let B := columnBasis N P Q hQ b
    change B (markedTranslate N P fixed (restrict γ) (B.symm (B _))) = B _
    rw [B.symm_apply_apply]
  have coords (x) : basis (columnDivision h j P R hr (columnEncode 1 P Q hQ b x)) =
      (columnSplit I p (residueMap _ h x)).1 := by
    unfold basis
    rw [columnEncode_coordinates h 1 j P R hr Q q hQ hq rfl b d hd]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i
      apply Prod.ext <;> simp [splitPureCopies,unscaleMark,columnSplit]
    · funext a
      simp [splitPureCopies,unscaleMark,columnSplit]
  have action (x : Col I (PairIndex I) → ZMod p) :
      columnSplit I p (reduceRepresentation h σ (restrict γ) x) =
        (mOneAct e (n : ZMod p) u c (columnSplit I p x).1,(columnSplit I p x).2) := by
    obtain ⟨w,rfl⟩ := residueMap_surjective _ h x
    change columnSplit I p (reduceAut h (σ (restrict γ)) (residueMap _ h w)) = _
    rw [reduceAut_apply]
    apply Prod.ext
    · change (columnSplit I p (residueMap _ h (σ (restrict γ) w))).1 = mOneAct _ _ _ _ _
      rw [← hm,← coords,← coords,act,columnDivision_action h j P R hr fixed base _ _ (comm γ)]
      change basis _ = basis (markedTranslate p R base γ (basis.symm (basis _)))
      rw [basis.symm_apply_apply]
    · exact column_pure (columnLinear N P Q hQ fixed b) β h (restrict γ)
        (column_fixed h j₀ hj₀ restrict comm₀ fix γ) w
  refine ⟨restrict γ,fun m Y => ?_⟩
  simpa only [LinearEquiv.apply_symm_apply] using action ((columnSplit I p).symm (m,Y))

#print axioms direct_split_column_image
end Q484.Height
