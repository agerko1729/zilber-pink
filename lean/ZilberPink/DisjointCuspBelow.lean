import ZilberPink.DisjointCuspTransfer

/-!
# The point test on an irreducible curve
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Coordinates Factors ModelObj TriangleCusp AffineLine
noncomputable section

variable {S : ModelObj} {r : ℕ} (V : Variation S.M r) (Y : Subvariety S.X)

def below := {x ∈ (Y : Set S.X) | V.pointOrbitRank x < V.data.e Y}

theorem curve_iff (hd : sdim Y ≤ 1) :
    (optima V.data.e (inside (Y : Set S.X))).Finite ↔ (below V Y).Finite := by
  letI := S.M.t1
  constructor
  · intro h
    obtain ⟨D,hD,hn,he⟩ := Variation.boundsDrops_of_finite h
    refine (S.M.finite_proper_curve hd hD hn.le hn.not_ge).subset ?_
    rintro x ⟨hx,ht⟩
    refine he (ZilberPink.point x) (singleton_subset_iff.mpr hx) ?_ rfl
    rwa [Variation.source_defect_sdim,S.point_dim,sub_zero,V.domain_point]
  intro h
  refine ((h.image (fun x => ZilberPink.point x)).insert Y).subset fun Z hz => ?_
  by_cases he : Z = Y
  · exact Or.inl he
  have hl := lt_of_le_of_ne (show Z ≤ Y from hz.1) he
  obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
  have hp : ZilberPink.point x = Z := by
    by_contra hn
    have h := sdim_strictMono S.smooth.1 hl
    have h' := sdim_strictMono S.smooth.1 (lt_of_le_of_ne (show ZilberPink.point x ≤ Z from singleton_subset_iff.mpr hx) hn)
    rw [S.point_dim] at h'
    omega
  have he := hz.2 Y Subset.rfl hl
  rw [←hp,Variation.source_defect_sdim,S.point_dim,sub_zero,V.domain_point] at he
  exact Or.inr ⟨x,⟨hz.1 hx,he⟩,hp⟩

theorem TwoPairs.rank {u : Fin 4 → ℂ} (h : TwoPairs u) : (parameterClasses u).ncard ≤ 2 := by
  let c (i : Fin 4) := {j | PeriodMatch (u i) (u j)}
  have he : parameterClasses u ⊆ {c 1,c 3} := by
    rintro _ ⟨i,_,rfl⟩
    fin_cases i
    · exact Or.inl ((same_class_iff (periods u) 0 1).mpr h.1)
    · exact Or.inl rfl
    · exact Or.inr ((same_class_iff (periods u) 2 3).mpr h.2)
    exact Or.inr rfl
  exact (ncard_le_ncard he).trans (by simpa using ncard_insert_le (c 1) {c 3})

def coincidences (Y : Subvariety (power 4).X) :=
  {x ∈ (Y : Set (power 4).X) | TwoPairs (values (origin.slot line 4) x)}

theorem finite_pairs_of_finite {C : Subvariety (power 4).X} (hd : sdim C ≤ 1) (ha : (joint 4).V.data.a C = 4)
    (h : (optima (joint 4).V.data.e (inside (C : Set (power 4).X))).Finite) :
    (coincidences C).Finite := by
  refine ((curve_iff (joint 4).V C hd).mp h).subset ?_
  rintro x ⟨hx,he⟩
  refine ⟨hx,?_⟩
  rw [Variation.source_defect_sdim,ha,rank_ordinary]
  have h := he.rank
  omega

variable {I : Type} {f : I → S.X → Space twice}
    (hf : ∀ i, S.M.RegularInCharts line.M (f i)) {k : ℕ} (e : Fin k → I)

def select (f : I → S.X → Space twice) (e : Fin k → I) : S.X → (power k).X :=
  S.powerMap origin line (fun _ => Classical.arbitrary origin.X) (f ∘ e)

include hf in
theorem select_regular : S.M.RegularInCharts (power k).M (select f e) :=
  S.regular_powerMap origin line (S.M.regular_const _ _) (fun i => hf (e i))

theorem select_values (x : S.X) : values (origin.slot line k) (select f e x) = values f x ∘ e :=
  funext fun j => congrArg coord (S.slot_powerMap origin line (fun _ => Classical.arbitrary origin.X) (f ∘ e) j x)

theorem select_full (hx : ∃ x ∈ (Y : Set S.X), Free (values f x ∘ e)) :
    (joint k).V.data.a ((select_regular hf e).imageClosure Y) = k := by
  obtain ⟨x,hx,h⟩ := hx
  have hn := ((joint k).V.domain_isGreatest ((select_regular hf e).imageClosure Y)).2
    ⟨select f e x,subset_closure ⟨x,hx,rfl⟩,rfl⟩
  rw [rank_ordinary,select_values,h.rank,Nat.card_fin] at hn
  exact le_antisymm (((joint k).V.domain_mono (le_whole _)).trans_eq (standard_power_domain origin k)) hn

theorem finite_selected {Q : Vec k → Prop} (hd : sdim Y ≤ 1)
    (hx : ∃ x ∈ (Y : Set S.X), ¬ Q (values f x ∘ e))
    (he : {y ∈ ((select_regular hf e).imageClosure Y : Set (power k).X) |
      Q (values (origin.slot line k) y)}.Finite) :
    {x ∈ (Y : Set S.X) | Q (values f x ∘ e)}.Finite := by
  letI := (power k).M.t1
  let A := {y ∈ ((select_regular hf e).imageClosure Y : Set (power k).X) | Q (values (origin.slot line k) y)}
  have hn : ¬ (Y : Set S.X) ⊆ (Y : Set S.X) ∩ select f e ⁻¹' A := by
    obtain ⟨x,hx,h⟩ := hx
    exact fun ht => h ((select_values e x) ▸ (ht hx).2.2)
  refine (S.M.finite_proper_curve hd (Y.isClosed.inter (he.isClosed.preimage (select_regular hf e).continuous))
    inter_subset_left hn).subset ?_
  exact fun x h => ⟨h.1,subset_closure ⟨x,h.1,rfl⟩,(select_values e x).symm ▸ h.2⟩

end
end ZilberPink.Legendre.DisjointCusp
