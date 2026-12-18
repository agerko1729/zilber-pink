import ZilberPink.Components

/-!
# Relative nondensity and finiteness of optima

On each irreducible closed input, suppose all subvarieties of
strictly smaller defect lie in a common proper closed subset.
Noetherian induction then gives finiteness of the optima on every
closed input. Conversely, when the base has finite dimension,
each strict drop lies in a proper optimum. Finiteness makes the
union of those optima closed and irreducibility makes it proper.
The integer function need not be monotone or bounded below.
-/

namespace ZilberPink

open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {e : Subvariety X → ℤ}

/-- The union of all strict drops relative to each irreducible
closed input lies in a proper closed subset of that input. -/
def NonDenseDrops (e : Subvariety X → ℤ) : Prop :=
  ∀ Y : Subvariety X, ∃ A : Set X, IsClosed A ∧ A ⊂ (Y : Set X) ∧
    ∀ Z ≤ Y, e Z < e Y → (Z : Set X) ⊆ A

/-- Only the descending chain condition is needed in this direction. -/
theorem NonDenseDrops.finite_optima [NoetherianSpace X] (h : NonDenseDrops e)
    (A : Set X) (hc : IsClosed A) : (optima e (inside A)).Finite := by
  letI : WellFoundedLT (Subvariety X) :=
    StrictMono.wellFoundedLT (f := fun Y : Subvariety X => (⟨Y, Y.isClosed⟩ : Closeds X))
      (fun _ _ hlt => hlt)
  apply finite_optima_inside_of_components e _ A hc
  intro Y
  have wf : WellFounded ((· < ·) : Subvariety X → Subvariety X → Prop) := wellFounded_lt
  induction Y using wf.induction with
  | h Y ih =>
    obtain ⟨B, hb, hby, hdrop⟩ := h Y
    have hf : (optima e (inside B)).Finite := by
      obtain ⟨S, hs, hcl, hir, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hb
      have hu : (⋃ C ∈ S, optima e (inside C)).Finite := by
        apply hs.biUnion
        intro C hC
        have hcb : C ⊆ B := he.symm ▸ subset_sUnion_of_mem hC
        have hcy : C ⊂ (Y : Set X) := lt_of_le_of_lt hcb hby
        exact ih ⟨C, hir C hC, hcl C hC⟩ hcy
      rw [he]
      exact hu.subset (optima_inside_sUnion_subset e hs hcl)
    apply (hf.insert Y).subset
    rintro Z ⟨hzy, hopt⟩
    by_cases he : Z = Y
    · exact Or.inl he
    have hlt : Z < Y := lt_of_le_of_ne hzy he
    refine Or.inr ⟨hdrop Z hzy (hopt Y Subset.rfl hlt), fun W hw hzw => ?_⟩
    exact hopt W (fun _ hx => hby.le (hw hx)) hzw

/-- In finite dimension every strict drop has an optimal enlargement
still of strictly smaller defect. -/
theorem nonDenseDrops_of_finite_optima [IrreducibleSpace X]
    (hfin : Order.height (whole X) < ⊤)
    (hf : ∀ Y : Subvariety X, (optima e (inside (Y : Set X))).Finite) : NonDenseDrops e := by
  classical
  intro Y
  let U := optima e (inside (Y : Set X)) \ {Y}
  let S := (fun W : Subvariety X => (W : Set X)) '' U
  have hs : S.Finite := ((hf Y).subset diff_subset).image _
  have hc : ∀ C ∈ S, IsClosed C := by
    rintro _ ⟨W, _, rfl⟩
    exact W.isClosed
  have hlt : ∀ C ∈ S, C ⊂ (Y : Set X) := by
    rintro _ ⟨W, ⟨hw, hn⟩, rfl⟩
    change W < Y
    exact lt_of_le_of_ne hw.1 hn
  refine ⟨⋃₀ S, ?_, ?_, ?_⟩
  · rw [sUnion_eq_biUnion]
    exact hs.isClosed_biUnion hc
  · refine lt_iff_le_not_ge.mpr ⟨sUnion_subset (fun C hC => (hlt C hC).le), fun hy => ?_⟩
    have he : (Y : Set X) ⊆ ⋃₀ (hs.toFinset : Set (Set X)) := by rwa [hs.coe_toFinset]
    obtain ⟨C, hC, hyc⟩ := isIrreducible_iff_sUnion_isClosed.mp Y.isIrreducible hs.toFinset
      (fun C hC => hc C (hs.mem_toFinset.mp hC)) he
    exact (hlt C (hs.mem_toFinset.mp hC)).not_ge hyc
  · intro Z hzy he
    have inc := sdim_strictMono hfin
    obtain ⟨W, hw, hzw, hcost⟩ := exists_optimal_above sdim e (inside (Y : Set X)) (sdim Y)
      (fun _ h => inc.monotone h) (fun _ _ _ _ h => inc h) hzy
    have hn : W ≠ Y := fun h => (hcost.trans_lt he).ne (congrArg e h)
    exact fun _ hx => ⟨W, ⟨W, ⟨hw, hn⟩, rfl⟩, hzw hx⟩

theorem nonDenseDrops_iff_finite_optima [NoetherianSpace X] [IrreducibleSpace X]
    (e : Subvariety X → ℤ) (hfin : Order.height (whole X) < ⊤) :
    NonDenseDrops e ↔ ∀ A : Set X, IsClosed A → (optima e (inside A)).Finite :=
  ⟨fun h => h.finite_optima, fun h => nonDenseDrops_of_finite_optima hfin (fun Y => h Y Y.isClosed)⟩

end ZilberPink
