import OMAStatements.S_mo_281107

open OMA.S_mo_281107 Set

theorem OMA.solution : type_of% @OMA.S_mo_281107.main := by
  classical
  refine ⟨1,by decide,?_⟩
  intro r k n i B _ _ hi hir V hV
  dsimp only
  let row (a : Fin k) (j : Fin n) : ℚ := B a j
  let M := Finset.univ.sup fun a : Fin k => Finset.univ.sup fun j : Fin n => (B a j).natAbs
  let LZ : Set (Fin n → ℤ) := (Submodule.span ℤ (Set.range fun a : Fin k => B a) : Set (Fin n → ℤ))
  have rank : Module.finrank ℚ (Submodule.span ℚ (range row)) = r := hV
  obtain ⟨v,hmem,_,hv⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (range row)
  have hdim : i ≤ Module.finrank ℚ (Submodule.span ℚ (range row)) := rank ▸ hir
  let e := Fin.castLEEmb hdim
  choose a ha using hmem
  have hrad : minimumRadius i LZ ≤ M := by
    apply Nat.sInf_le
    refine ⟨fun b => B (a (e b)),?_,?_⟩
    · have he := hv.comp e e.injective
      change LinearIndependent ℚ (fun b : Fin i => row (a (e b)))
      simpa only [ha, Function.comp_def] using he
    · intro b
      refine ⟨Submodule.subset_span ⟨a (e b),rfl⟩,?_⟩
      intro j
      exact (Finset.le_sup (f := fun l : Fin n => (B (a (e b)) l).natAbs) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun a : Fin k => Finset.univ.sup fun l : Fin n => (B a l).natAbs)
          (Finset.mem_univ (a (e b))))
  have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  calc
    _ ≤ minimumRadius i LZ := Nat.sub_le _ _
    _ ≤ M := hrad
    _ ≤ 2^(Nat.log 2 M + 1) := hpow.le
    _ ≤ 2^(1*(i+Nat.log 2 M)) := Nat.pow_le_pow_right (by decide) (by omega)
