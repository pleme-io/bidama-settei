{
  description = "bidama-settei, a blue distribution";

  inputs.blue.url = "github:pleme-io/blue";
  inputs.forge-gen.url = "github:pleme-io/forge-gen";

  outputs =
    { blue, forge-gen, ... }:
    let
      project = blue.lib.project { src = ./.; };
      contractFresh =
        system:
        blue.inputs.nixpkgs.legacyPackages.${system}.runCommand "presence-contract-fresh"
          {
            nativeBuildInputs = [ forge-gen.packages.${system}.default ];
          }
          ''
            cp ${./bidamas/settei/presence/contract/contract.b} contract.b
            chmod u+w contract.b
            forge-gen render --target blue-types \
              --input ${./bidamas/settei/presence/fixtures/model-socket.schema.yaml} \
              --out contract.b --package contract --check
            touch $out
          '';
    in
    project
    // {
      checks = builtins.mapAttrs (
        system: checks: checks // { presence-contract-fresh = contractFresh system; }
      ) project.checks;
    };
}
