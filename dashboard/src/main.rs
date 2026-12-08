use std::process::ExitCode;

use clap::Parser;

#[tokio::main]
async fn main() -> ExitCode {
    tracing_subscriber::fmt()
        .with_env_filter(
            tracing_subscriber::EnvFilter::try_from_default_env().unwrap_or_else(|_| "info,sqlx=warn".into()),
        )
        .with_writer(std::io::stderr)
        .init();
    let cli = app::settings::Cli::parse();
    let settings = match app::settings::Settings::from_cli(cli) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("frontier-dash: {e:#}");
            return ExitCode::from(2);
        }
    };
    match app::server::serve(settings).await {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("frontier-dash: {e:#}");
            ExitCode::FAILURE
        }
    }
}
