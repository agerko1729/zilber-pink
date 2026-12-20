import ZilberPink.ParallelTransport
import ZilberPink.ParallelGenerators

/-!
# Uniform generation on planes with a bounded number of punctures
-/

namespace ZilberPink.PathCover

open Coordinates Set Function Filter
open scoped Topology
noncomputable section

private def differences (m : ℕ) : MvPolynomial (Fin m) ℂ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X j)

private theorem differences_ne {m : ℕ} (u : Vec m) : MvPolynomial.eval u (differences m) ≠ 0 ↔ Injective u := by
  simp only [differences,map_prod,map_sub,MvPolynomial.eval_X,Finset.prod_ne_zero_iff,Finset.mem_erase,
    Finset.mem_univ,and_true,forall_const,sub_ne_zero]
  exact ⟨fun h i j he => by_contra fun hn => h i j (Ne.symm hn) he,fun h i j hn he => hn (h he).symm⟩

private theorem move_range {m : ℕ} {u v : Vec m} (hu : Injective u) (hv : Injective v) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z ∈ range v ↔ z ∈ range u := by
  cases m with
  | zero => exact ⟨Homeomorph.refl _,by simp⟩
  | succ m =>
    obtain ⟨q,hq⟩ := (pathConnected_polynomial ((differences_ne u).mpr hu)).joinedIn u
      ((differences_ne u).mpr hu) v ((differences_ne v).mpr hv)
    have h (a) : ∃ E : PlaneMotion, ∀ᶠ t in 𝓝 a, E.follows (fun t => range (q t)) (fun t => q t 0) a t := by
      have hcont : ∀ᶠ t in 𝓝 a, ContinuousAt q t := .of_forall fun _ => q.continuous.continuousAt
      obtain ⟨E,hE⟩ := PlaneMotion.exists_near hcont ((differences_ne _).mp (hq a))
      refine ⟨E,hE.mono fun t ht => ⟨fun z => ?_,ht 0⟩⟩
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨i,(E.map t).injective ((ht i).trans hi)⟩
      rintro ⟨i,rfl⟩
      exact ⟨i,(ht i).symm⟩
    obtain ⟨E,_,hE⟩ := PlaneMotion.exists_global h
    exact ⟨E.map 1,by simpa only [q.source,q.target] using (hE 1).1⟩

theorem punctured_homeomorph {P Q : Finset ℂ} (h : P.card = Q.card) : Nonempty (punctured P ≃ₜ punctured Q) := by
  classical
  let u : Fin P.card ≃ ↥P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let v : Fin P.card ≃ ↥Q := (Fintype.equivFinOfCardEq ((Fintype.card_coe Q).trans h.symm)).symm
  obtain ⟨e,he⟩ := move_range (Subtype.val_injective.comp u.injective) (Subtype.val_injective.comp v.injective)
  have hp : range (Subtype.val ∘ u) = (P:Set ℂ) := by rw [range_comp,u.surjective.range_eq,image_univ,Subtype.range_val]
  have hq : range (Subtype.val ∘ v) = (Q:Set ℂ) := by rw [range_comp,v.surjective.range_eq,image_univ,Subtype.range_val]
  rw [hp,hq] at he
  exact ⟨e.subtype fun z => not_congr (he z).symm⟩

theorem punctured_fg (P : Finset ℂ) (w : punctured P) : Group.FG (FundamentalGroup _ w) := by
  obtain ⟨S,hS,h⟩ := Coordinates.AffineLine.finite_alphabet _ w
  exact Group.fg_iff_monoid_fg.mpr (Monoid.fg_iff.mpr ⟨S,h,hS⟩)

private theorem punctured_rank (n : ℕ) : ∃ k, ∀ P : Finset ℂ, P.card = n → ∀ w : punctured P,
    letI := punctured_fg P w
    Group.rank (FundamentalGroup _ w) ≤ k := by
  by_cases hn : ∃ Q : Finset ℂ, Q.card = n
  · obtain ⟨Q,hQ⟩ := hn
    haveI := pathConnected_punctured Q
    let z : punctured Q := Classical.choice inferInstance
    haveI := punctured_fg Q z
    refine ⟨Group.rank (FundamentalGroup _ z),fun P hP w => ?_⟩
    haveI := punctured_fg P w
    obtain ⟨e⟩ := punctured_homeomorph (hP.trans hQ.symm)
    let f := loopEquiv (hasBasis_of_isOpen (isOpen_punctured _)) (hasBasis_of_isOpen (isOpen_punctured _)) e w
    exact (Group.rank_congr (f.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (e w) z)))).le
  exact ⟨0,fun P h => (hn ⟨P,h⟩).elim⟩

theorem punctured_uniform_rank (n : ℕ) : ∃ k, ∀ P : Finset ℂ, P.card ≤ n → ∀ w : punctured P,
    letI := punctured_fg P w
    Group.rank (FundamentalGroup _ w) ≤ k := by
  choose t ht using punctured_rank
  exact ⟨(Finset.range (n+1)).sup t,fun P hP w =>
    (ht P.card P rfl w).trans (Finset.le_sup (f:=t) (Finset.mem_range.mpr (Nat.lt_succ_of_le hP)))⟩

end
end ZilberPink.PathCover
